import java.io.BufferedReader;
import java.io.FileReader;
import java.io.PrintWriter;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Consumer;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.LinkedHashSet;

public class GeneradorASM {

    private static class Instruccion {
        int indiceOriginal = -1;
        String operador, operando1, operando2;
        boolean esEtiqueta = false;
        String etiquetaNombre = null;

        public Instruccion(int idx, String op, String o1, String o2) {
            this.indiceOriginal = idx;
            this.operador = (op != null) ? op.trim() : null;
            this.operando1 = (o1 != null && !o1.trim().isEmpty() && !o1.trim().equals("-")) ? o1.trim() : null;
            this.operando2 = (o2 != null && !o2.trim().isEmpty() && !o2.trim().equals("-")) ? o2.trim() : null;
        }

        public Instruccion(String etiqueta) {
            this.esEtiqueta = true;
            this.etiquetaNombre = etiqueta.trim();
            this.operador = "label";
        }
    }

    private final List<Instruccion> instruccionesGlobales = new ArrayList<>();
    private final Map<String, List<Instruccion>> mapaFunciones = new HashMap<>();
    private final PrintWriter writer;
    private final Set<String> helpersRequeridos = new HashSet<>();
    private final Map<String, JCSharp.Simbolo> tablaSimbolos;
    private final Map<String, JCSharp.FuncionSimbolo> tablaFunciones;
    private final Map<String, JCSharp.ArregloSimbolo> tablaArreglos;
    private final Map<String, String> stringLiterals = new HashMap<>();
    private int strLiteralCounter = 0;
    private final Set<String> globalVariables = new HashSet<>();
    private RegisterAllocator regAllocator;
    private Map<String, Integer> offsetsVariables;
    private int stackSizeActual;
    private String funcActualNombre;
    private final List<String> paramsParaCall = new ArrayList<>();
    private Map<String, String> tempTypes;
    private static final String[] REGISTROS_DISPONIBLES = {
            "r12", "r13", "r14", "r15", "rbx", "rsi", "rdi",
            "r10", "r11"
    };
    private static final String[] REGISTROS_ARGS = { "rcx", "rdx", "r8", "r9" };

    private class RegisterAllocator {
        private final Map<String, String> varEnRegistro = new HashMap<>();
        private final Map<String, String> registroOcupadoPor = new HashMap<>();
        private final Set<String> registrosLibres = new LinkedHashSet<>();
        private final Map<String, Integer> offsets;
        private final Map<String, String> tempTypes;

        public RegisterAllocator(Map<String, Integer> offsets, Map<String, String> tempTypes) {
            this.offsets = offsets;
            this.tempTypes = (tempTypes != null) ? tempTypes : new HashMap<>();
            for (String reg : REGISTROS_DISPONIBLES) {
                registrosLibres.add(reg);
            }
        }

        public String getRegister(String operando) {
            return getRegister(operando, null);
        }

        public String getRegister(String operando, Set<String> excluir) {
            if (operando == null) {
                writer.println("  ; ERROR INTERNO: Intento de obtener registro para operando null.");
                return "rax";
            }
            if (esLiteral(operando)) {
                String literalVal = normalizarLiteral(operando);
                if (literalVal.startsWith("str_")) {
                    writer.println("  lea rax, [rel " + literalVal + "]");
                } else {
                    if (excluir != null && excluir.contains("rax")) {
                        String tempReg = encontrarRegistroLibre(excluir);
                        writer.println("  mov " + tempReg + ", " + literalVal + " ");
                        return tempReg;
                    }
                    writer.println("  mov rax, " + literalVal);
                }
                return "rax";
            }

            if (esVariable(operando)) {
                // CORRECCIÓN GLOBAL: Manejo unificado para cualquier variable global
                if (globalVariables.contains(operando)) {
                    if (varEnRegistro.containsKey(operando)) {
                        String reg = varEnRegistro.get(operando);
                        if (excluir != null && excluir.contains(reg)) {
                            String newReg = encontrarRegistroLibre(excluir);
                            writer.println("  mov " + newReg + ", " + reg + " ; Mover global cacheado a newReg");
                            varEnRegistro.remove(operando);
                            registroOcupadoPor.remove(reg);
                            registrosLibres.add(reg);
                            varEnRegistro.put(operando, newReg);
                            registroOcupadoPor.put(newReg, operando);
                            return newReg;
                        }
                        return reg;
                    }

                    String reg = encontrarRegistroLibre(excluir);
                    JCSharp.Simbolo simbolo = tablaSimbolos.get(operando);
                    int tipoDato = (simbolo != null) ? simbolo.tipoDato : JCSharp.TOK_DATO_ENTERO;

                    // Si es temporal mapeado a global, intentar deducir tipo
                    if (simbolo == null && tempTypes.containsKey(operando)) {
                        String tStr = tempTypes.get(operando);
                        // CORRECCIÓN AQUI: Añadido chequeo para punteros
                        if ("float".equals(tStr) || "string".equals(tStr) || (tStr != null && tStr.startsWith("pointer")))
                            tipoDato = JCSharp.TOK_DATO_FLOTANTE; // Tratamos punteros como 64 bits
                        else if ("bool".equals(tStr) || "char".equals(tStr))
                            tipoDato = JCSharp.TOK_DATO_BOOLEANO;
                    }

                    String instr = "mov";
                    String size = "qword";

                    if (esArreglo(operando)) {
                        instr = "mov";
                        size = "qword";
                    } else {
                        switch (tipoDato) {
                            case JCSharp.TOK_DATO_ENTERO:
                                instr = "movsx";
                                size = "dword";
                                break;
                            case JCSharp.TOK_DATO_BOOLEANO:
                            case JCSharp.TOK_DATO_CARACTER:
                                instr = "movzx";
                                size = "byte";
                                break;
                            default: // String, Float, Punteros
                                instr = "mov";
                                size = "qword";
                                break;
                        }
                    }

                    writer.println("  " + instr + " " + reg + ", " + size + " [rel " + operando + "] ; Cargar Global");

                    varEnRegistro.put(operando, reg);
                    registroOcupadoPor.put(reg, operando);
                    return reg;
                }

                // Lógica para Variables Locales (Stack)
                if (varEnRegistro.containsKey(operando)) {
                    String reg = varEnRegistro.get(operando);
                    if (excluir != null && excluir.contains(reg)) {
                        String newReg = encontrarRegistroLibre(excluir);
                        writer.println("  mov " + newReg + ", " + reg + " ");
                        varEnRegistro.remove(operando);
                        registroOcupadoPor.remove(reg);
                        registrosLibres.add(reg);

                        varEnRegistro.put(operando, newReg);
                        registroOcupadoPor.put(newReg, operando);
                        return newReg;
                    }
                    return varEnRegistro.get(operando);
                }

                String reg = encontrarRegistroLibre(excluir);
                JCSharp.Simbolo simbolo = tablaSimbolos.get(operando);
                Integer offset = (simbolo != null) ? simbolo.offset : offsets.get(operando);

                if (offset == null) {
                    writer.println("  ; ERROR INTERNO: Variable '" + operando + "' sin offset asignado en la pila.");
                } else {
                    String instruccionCarga = "mov";
                    String tipoCarga = "qword";

                    int tipo = JCSharp.TOK_DATO_ENTERO;
                    if (simbolo != null)
                        tipo = simbolo.tipoDato;
                    else if (tempTypes.containsKey(operando)) {
                        String ts = tempTypes.get(operando);
                        // CORRECCIÓN CRITICA AQUI: Añadido chequeo para startswith("pointer")
                        if ("char".equals(ts) || "bool".equals(ts))
                            tipo = JCSharp.TOK_DATO_BOOLEANO;
                        else if ("float".equals(ts) || "string".equals(ts) || (ts != null && ts.startsWith("pointer")))
                            tipo = JCSharp.TOK_DATO_FLOTANTE; // Usamos FLOTANTE como alias para 64-bit/QWORD
                    }

                    if (esArreglo(operando)) {
                        tipoCarga = "qword";
                        instruccionCarga = "mov";
                    } else {
                        switch (tipo) {
                            case JCSharp.TOK_DATO_CARACTER:
                            case JCSharp.TOK_DATO_BOOLEANO:
                                tipoCarga = "byte";
                                instruccionCarga = "movzx";
                                break;
                            case JCSharp.TOK_DATO_ENTERO:
                                tipoCarga = "dword";
                                instruccionCarga = "movsx";
                                break;
                            default:
                                // Punteros, Floats, Strings caen aquí (64 bits)
                                tipoCarga = "qword";
                                instruccionCarga = "mov";
                                break;
                        }
                    }
                    writer.println("  " + instruccionCarga + " " + reg + ", " + tipoCarga + " [rbp + " + offset + "]");
                }
                varEnRegistro.put(operando, reg);
                registroOcupadoPor.put(reg, operando);
                return reg;
            }
            writer.println("  ; ERROR: getRegister llamado con operando no variable/literal: " + operando);
            writer.println("  mov rax, 0");
            return "rax";
        }

        public String getRegisterDestino(String variable) {
            return getRegisterDestino(variable, null);
        }

        public String getRegisterDestino(String variable, Set<String> excluir) {
            if (variable == null) {
                writer.println("  ; ERROR INTERNO: Intento de obtener registro destino para variable null.");
                return "rax";
            }
            if (!esVariable(variable)) {
                writer.println("  ; ERROR INTERNO: getRegisterDestino llamado con no variable: " + variable);
                return "rax";
            }

            if (varEnRegistro.containsKey(variable)) {
                String reg = varEnRegistro.get(variable);
                if (excluir != null && excluir.contains(reg)) {
                    String newReg = encontrarRegistroLibre(excluir);
                    writer.println("  mov " + newReg + ", " + reg + " ");
                    varEnRegistro.remove(variable);
                    registroOcupadoPor.remove(reg);
                    registrosLibres.add(reg);

                    varEnRegistro.put(variable, newReg);
                    registroOcupadoPor.put(newReg, variable);
                    return newReg;
                }
                return reg;
            }
            String reg = encontrarRegistroLibre(excluir);

            // Solo validamos offset si NO es global
            if (!globalVariables.contains(variable)) {
                JCSharp.Simbolo simbolo = tablaSimbolos.get(variable);
                Integer offset = (simbolo != null) ? simbolo.offset : offsets.get(variable);
                if (offset == null) {
                    writer.println("  ; ERROR INTERNO: Variable destino '" + variable + "' sin offset asignado.");
                }
            }

            varEnRegistro.put(variable, reg);
            registroOcupadoPor.put(reg, variable);
            return reg;
        }

        private String encontrarRegistroLibre(Set<String> excluir) {
            for (String reg : REGISTROS_DISPONIBLES) {
                if (registrosLibres.contains(reg)) {
                    if (excluir == null || !excluir.contains(reg)) {
                        registrosLibres.remove(reg);
                        return reg;
                    }
                }
            }

            String regADerramar = null;
            for (String reg : REGISTROS_DISPONIBLES) {
                if (excluir == null || !excluir.contains(reg)) {
                    regADerramar = reg;
                    break;
                }
            }
            if (regADerramar == null) {
                writer.println("  ; ADVERTENCIA: No se pudo encontrar un registro de spill no excluido. Forzando r12.");
                regADerramar = "r12";
            }

            String varDerramada = registroOcupadoPor.get(regADerramar);
            if (varDerramada != null) {

                if (globalVariables.contains(varDerramada)) {
                    writer.println("  ; --- INFO: Liberando registro " + regADerramar + " (de global " + varDerramada
                            + ", no necesita spill)");
                    varEnRegistro.remove(varDerramada);
                    registroOcupadoPor.remove(regADerramar);
                    registrosLibres.add(regADerramar);

                    if (excluir == null || !excluir.contains(regADerramar)) {
                        registrosLibres.remove(regADerramar);
                        return regADerramar;
                    } else {

                        return encontrarRegistroLibre(excluir);
                    }
                }

                Integer offset = offsets.get(varDerramada);
                if (offset != null) {
                    writer.println("  ; --- SPILL: Guardando " + varDerramada + " desde " + regADerramar);

                    JCSharp.Simbolo simbolo = tablaSimbolos.get(varDerramada);
                    int tipoDato = -1;

                    if (simbolo != null) {
                        tipoDato = simbolo.tipoDato;
                    } else if (tempTypes.containsKey(varDerramada)) {
                        String tipoStr = tempTypes.get(varDerramada);
                        if ("float".equals(tipoStr) || tipoStr.startsWith("pointer_") || "string".equals(tipoStr)) {
                            tipoDato = JCSharp.TOK_DATO_FLOTANTE;
                        } else if ("char".equals(tipoStr)) {
                            tipoDato = JCSharp.TOK_DATO_CARACTER;
                        } else if ("bool".equals(tipoStr)) {
                            tipoDato = JCSharp.TOK_DATO_BOOLEANO;
                        } else {
                            tipoDato = JCSharp.TOK_DATO_ENTERO;
                        }
                    } else {
                        tipoDato = JCSharp.TOK_DATO_ENTERO;
                    }

                    String instruccionEscritura;
                    String regFuente;

                    if (esArreglo(varDerramada)) {
                        instruccionEscritura = "mov qword";
                        regFuente = regADerramar;
                    } else {
                        switch (tipoDato) {
                            case JCSharp.TOK_DATO_FLOTANTE:
                            case JCSharp.TOK_DATO_CADENA:
                            case JCSharp.TOK_DATO_ENTERO:
                                // Nota: Para spills de enteros, es seguro usar qword para guardar todo el
                                // registro
                                instruccionEscritura = "mov qword";
                                regFuente = regADerramar;
                                break;
                            case JCSharp.TOK_DATO_CARACTER:
                            case JCSharp.TOK_DATO_BOOLEANO:
                                instruccionEscritura = "mov byte";
                                regFuente = get8BitRegisterName(regADerramar);
                                break;
                            default:
                                instruccionEscritura = "mov qword";
                                regFuente = regADerramar;
                                break;
                        }
                    }
                    writer.println("  " + instruccionEscritura + " [rbp + " + offset + "], " + regFuente);

                    varEnRegistro.remove(varDerramada);
                    registroOcupadoPor.remove(regADerramar);
                    registrosLibres.add(regADerramar);
                } else {
                    writer.println(
                            "  ; ERROR INTERNO: Intento de derramar variable '" + varDerramada + "' sin offset.");
                }
            } else {
                writer.println("  ; INFO: Reutilizando registro de spill " + regADerramar);
            }

            if (registrosLibres.contains(regADerramar)) {
                registrosLibres.remove(regADerramar);
            }
            return regADerramar;
        }

        public void writeBackVariable(String variable, String registroActual) {
            if (variable == null || registroActual == null) {
                return;
            }

            JCSharp.Simbolo simbolo = tablaSimbolos.get(variable);
            int tipoDato = JCSharp.TOK_DATO_ENTERO;
            if (simbolo != null)
                tipoDato = simbolo.tipoDato;
            else if (tempTypes.containsKey(variable)) {
                String tStr = tempTypes.get(variable);
                if ("float".equals(tStr) || "string".equals(tStr) || (tStr != null && tStr.startsWith("pointer")))
                    tipoDato = JCSharp.TOK_DATO_FLOTANTE;
                else if ("bool".equals(tStr) || "char".equals(tStr))
                    tipoDato = JCSharp.TOK_DATO_BOOLEANO;
            }

            // CORRECCIÓN GLOBAL: Escribir en [rel var] si es global
            if (globalVariables.contains(variable)) {
                String instr = "mov qword";
                String regSrc = registroActual;

                if (esArreglo(variable)) {
                    // Los arreglos son punteros (64 bits)
                    instr = "mov qword";
                    regSrc = registroActual;
                } else {
                    switch (tipoDato) {
                        case JCSharp.TOK_DATO_ENTERO:
                            instr = "mov dword";
                            regSrc = get32BitRegisterName(registroActual);
                            break;
                        case JCSharp.TOK_DATO_BOOLEANO:
                        case JCSharp.TOK_DATO_CARACTER:
                            instr = "mov byte";
                            regSrc = get8BitRegisterName(registroActual);
                            break;
                        default: // String, Float
                            instr = "mov qword";
                            break;
                    }
                }

                writer.println("  ; Escribiendo Global " + variable);
                writer.println("  " + instr + " [rel " + variable + "], " + regSrc);
                return;
            }

            // Lógica para Variables Locales
            Integer offset = (simbolo != null) ? simbolo.offset : offsets.get(variable);

            if (offset != null) {
                String instruccionEscritura = "mov qword";
                String regFuente = registroActual;

                if (esArreglo(variable)) {
                    instruccionEscritura = "mov qword";
                    regFuente = registroActual;
                } else {
                    switch (tipoDato) {
                        case JCSharp.TOK_DATO_ENTERO:
                            instruccionEscritura = "mov dword";
                            regFuente = get32BitRegisterName(registroActual);
                            break;
                        case JCSharp.TOK_DATO_CARACTER:
                        case JCSharp.TOK_DATO_BOOLEANO:
                            instruccionEscritura = "mov byte";
                            regFuente = get8BitRegisterName(registroActual);
                            break;
                        default:
                            instruccionEscritura = "mov qword";
                            break;
                    }
                }

                writer.println("  ; Escribiendo " + instruccionEscritura + " de " + variable + " a la pila");
                writer.println("  " + instruccionEscritura + " [rbp + " + offset + "], " + regFuente);

            } else {
                writer.println("    ; INFO: Variable '" + variable + "' en registro " + registroActual
                        + " no tiene offset local ni es global");
            }
        }

        public void limpiarRegistros() {
            varEnRegistro.clear();
            registroOcupadoPor.clear();
            registrosLibres.clear();
            for (String reg : REGISTROS_DISPONIBLES) {
                registrosLibres.add(reg);
            }
            writer.println("  ; --- Registros limpiados ---");
        }

        public void invalidateVariable(String variable) {
            if (variable == null) {
                return;
            }
            if (varEnRegistro.containsKey(variable)) {
                String reg = varEnRegistro.get(variable);
                writer.println("  ; --- INVALIDADO: " + variable + " ya no está actualizado en " + reg);
                varEnRegistro.remove(variable);
                registroOcupadoPor.remove(reg);
                registrosLibres.add(reg);
            }
        }

        public void invalidateCallerSavedRegisters() {

            String[] volatileRegisters = { "rax", "rcx", "rdx", "r8", "r9", "r10", "r11" };

            for (String reg : volatileRegisters) {
                if (reg == null)
                    continue;

                String varEnRegistro = registroOcupadoPor.get(reg);
                if (varEnRegistro != null) {
                    invalidateVariable(varEnRegistro);
                }
            }

        }

        public void freeTempRegister(String reg) {
            if (reg != null && java.util.Arrays.asList(REGISTROS_DISPONIBLES).contains(reg)) {
                if (registroOcupadoPor.containsKey(reg)) {
                    String var = registroOcupadoPor.get(reg);
                    varEnRegistro.remove(var);
                    registroOcupadoPor.remove(reg);
                }
                registrosLibres.add(reg);
            }
        }

    }

    public GeneradorASM(String archivoCIO,
            Map<String, JCSharp.Simbolo> tablaSimbolos,
            Map<String, JCSharp.FuncionSimbolo> tablaFunciones,
            Map<String, JCSharp.ArregloSimbolo> tablaArreglos,
            String archivoASM) throws Exception {
        this.writer = new PrintWriter(archivoASM, "UTF-8");
        this.tablaSimbolos = (tablaSimbolos != null) ? tablaSimbolos : new HashMap<>();
        this.tablaFunciones = (tablaFunciones != null) ? tablaFunciones : new HashMap<>();
        this.tablaArreglos = (tablaArreglos != null) ? tablaArreglos : new HashMap<>();
        leerYParsearCIO(archivoCIO);
    }

    private void leerYParsearCIO(String archivoCIO) throws Exception {
        List<Instruccion> listaActual = instruccionesGlobales;
        try (BufferedReader br = new BufferedReader(new FileReader(archivoCIO))) {
            String l;
            int lineNumber = 0;
            while ((l = br.readLine()) != null) {
                lineNumber++;
                l = l.trim();
                if (l.isEmpty() || l.equals("begin:") || l.equals("end:")) {
                    continue;
                }

                if (l.startsWith("FUNC_")) {
                    String nombre = l.substring(5, l.indexOf(':'));
                    listaActual = new ArrayList<>();
                    mapaFunciones.put(nombre, listaActual);
                } else if (l.startsWith("END_FUNC")) {
                    listaActual = instruccionesGlobales;
                } else {
                    Instruccion instruccionParseada = parsearLineaCIO(l);
                    if (instruccionParseada != null) {
                        listaActual.add(instruccionParseada);
                    } else {
                        System.err.println(
                                "ADVERTENCIA: No se pudo parsear la línea " + lineNumber + " del archivo .cio: " + l);
                    }
                }
            }
        } catch (Exception e) {
            System.err.println("Error leyendo o parseando el archivo .cio: " + archivoCIO);
            throw e;
        }
    }

    private Instruccion parsearLineaCIO(String l) {
        if (l.endsWith(":")) {
            return new Instruccion(l.substring(0, l.length() - 1));
        }
        Matcher m = Pattern.compile(
                "^\\((\\d+)\\)\\s*([^,]+)(?:,\\s*(\".*?\"|'[^']'|[^,-][^,]*|-))?(?:,\\s*(\".*?\"|'[^']'|[^,-][^,]*|-))?")
                .matcher(l);
        if (m.matches()) {
            try {
                int idx = Integer.parseInt(m.group(1));
                String op = m.group(2).trim();
                String o1 = m.group(3) != null ? m.group(3).trim() : null;
                if ("-".equals(o1)) {
                    o1 = null;
                }
                String o2 = m.group(4) != null ? m.group(4).trim() : null;
                if ("-".equals(o2)) {
                    o2 = null;
                }

                return new Instruccion(idx, op, o1, o2);
            } catch (NumberFormatException e) {
                System.err.println("Error parseando índice en línea: " + l);
                return null;
            }
        }
        System.err.println("Error: Formato de línea .cio no reconocido: " + l);
        return null;
    }

    public void generar() {
        escribirCabecera();
        recolectarDatosGlobales();
        this.tempTypes = new HashMap<>();
        analizarDependencias();
        escribirSeccionDatos();
        escribirSeccionTexto();
        for (Map.Entry<String, List<Instruccion>> entry : mapaFunciones.entrySet()) {
            compilarFuncion(entry.getKey(), entry.getValue());
        }
        compilarMain();
        writer.close();
    }

    private void escribirCabecera() {
        writer.println("; --- Generado por JCSharp Compiler ---");
        writer.println("; --- Creadores del lenguaje JCSharp y del Compiler ---");
        writer.println("; --- Roberto Joaquin Garcia Hernandez ---");
        writer.println("; --- Sarely Xala Hernandez ---");
        writer.println("; --- Jesus Antonio Lara Lopez ---");
        writer.println("global main");
        writer.println("extern printf, scanf, malloc, exit, system, getchar, sprintf, strlen, fflush, strcmp");
    }

    private void recolectarDatosGlobales() {
        Consumer<List<Instruccion>> stringCollector = (lista) -> {
            if (lista == null)
                return;
            for (Instruccion i : lista) {
                if (i == null)
                    continue;
                if (esStringLiteral(i.operando1) && !stringLiterals.containsKey(i.operando1)) {
                    stringLiterals.put(i.operando1, "str_" + strLiteralCounter++);
                }
                if (esStringLiteral(i.operando2) && !stringLiterals.containsKey(i.operando2)) {
                    stringLiterals.put(i.operando2, "str_" + strLiteralCounter++);
                }
            }
        };

        stringCollector.accept(instruccionesGlobales);
        for (List<Instruccion> funcInstr : mapaFunciones.values()) {
            stringCollector.accept(funcInstr);
        }

        for (Instruccion i : instruccionesGlobales) {
            if (i == null)
                continue;

            if (i.operando1 != null) {
                if (i.operando1.startsWith("$") || i.operando1.startsWith("@") || i.operando1.startsWith("#")) {
                    globalVariables.add(i.operando1);
                }
            }

            if (i.operando2 != null) {
                if (i.operando2.startsWith("$") || i.operando2.startsWith("@") || i.operando2.startsWith("#")) {
                    globalVariables.add(i.operando2);
                }
            }
        }
    }

    private void escribirSeccionDatos() {
        writer.println("\nsection .data");

        if (helpersRequeridos.contains("PRINT_INT") || helpersRequeridos.contains("READ_INT")
                || helpersRequeridos.contains("READ_BOOL")) {
            writer.println("  fmt_int db \"%d\", 0");
        }
        if (helpersRequeridos.contains("PRINT_STRING") || helpersRequeridos.contains("READ_STRING")
                || helpersRequeridos.contains("ERROR_FATAL")) {
            writer.println("  fmt_str db \"%s\", 0");
        }
        if (helpersRequeridos.contains("PRINT_CHAR")) {
            writer.println("  fmt_char db \"%c\", 0");
        }
        if (helpersRequeridos.contains("PRINT_NL")) {
            writer.println("  fmt_nl db 10, 0");
        }
        if (helpersRequeridos.contains("PAUSA")) {
            writer.println(
                    "  prompt_pausa db \"Querido usuario, por favor presione tecla enter para terminar..... :)\", 10, 0");
        }
        if (helpersRequeridos.contains("CHCP")) {
            writer.println(
                    "  chcp_cmd db \"chcp 1252 > nul\", 0 ; Comando para cambiar a Windows-1252 (nul para ocultar salida)");
        }
        if (helpersRequeridos.contains("READ_CHAR")) {
            writer.println("  fmt_read_char db \" %c\", 0 ; Espacio inicial para consumir whitespace (para chars)");
        }
        if (helpersRequeridos.contains("INT_TO_STR")) {
            writer.println("  fmt_int_to_str db \"%lld\", 0");
        }
        if (helpersRequeridos.contains("CONCAT")) {
            writer.println("  fmt_str_str db \"%s%s\", 0");
        }
        if (helpersRequeridos.contains("PRINT_BOOL") || helpersRequeridos.contains("BOOL_TO_STR")) {
            writer.println("  fmt_bool_true db \"true\", 0");
            writer.println("  fmt_bool_false db \"false\", 0");
        }
        if (helpersRequeridos.contains("READ_FLOAT")) {
            writer.println("  fmt_read_float db \"%lf\", 0");
        }
        if (helpersRequeridos.contains("PRINT_FLOAT")) {
            writer.println("  fmt_print_float db \"%f\", 0");
        }
        if (helpersRequeridos.contains("FLOAT_TO_STR")) {
            writer.println("  fmt_float_to_str db \"%f\", 0");
        }
        if (helpersRequeridos.contains("ERROR_DIV_CERO")) {
            writer.println("  err_div_cero db \"Error en tiempo de ejecucion: Division por cero.\", 10, 0");
        }
        if (helpersRequeridos.contains("ERROR_INDICE_FUERA_RANGO")) {
            writer.println(
                    "  err_indice_fuera_rango db \"Error en tiempo de ejecucion: Indice fuera de rango.\", 10, 0");
        }
        for (Map.Entry<String, String> entry : stringLiterals.entrySet()) {
            String val = entry.getKey().substring(1, Math.max(1, entry.getKey().length() - 1));

            val = val.replace("\\n", "\n")
                    .replace("\\t", "\t")
                    .replace("\\r", "\r")
                    .replace("\\\"", "\"")
                    .replace("\\\\", "\\");

            StringBuilder dbLine = new StringBuilder();
            dbLine.append("  ").append(entry.getValue()).append(" db ");

            boolean inString = false;
            for (int i = 0; i < val.length(); i++) {
                char c = val.charAt(i);

                if (c >= 32 && c <= 126 && c != '`') {
                    if (!inString) {
                        dbLine.append("`");
                        inString = true;
                    }
                    dbLine.append(c);
                } else {

                    if (inString) {
                        dbLine.append("`, ");
                        inString = false;
                    }

                    dbLine.append((int) c).append(", ");
                }
            }

            if (inString) {
                dbLine.append("`, 0");
            } else {
                dbLine.append("0");
            }

            writer.println(dbLine.toString());
        }
        writer.println("\nsection .bss");
        if (helpersRequeridos.contains("READ_BOOL") ||
                helpersRequeridos.contains("FLOAT_TO_STR") ||
                helpersRequeridos.contains("INT_TO_STR") ||
                helpersRequeridos.contains("CHAR_TO_STR")) {
            writer.println("  int_buffer resb 32");
        }
        if (helpersRequeridos.contains("READ_STRING")) {
            writer.println("  str_buffer resb 256");
        }

        for (String globalVar : globalVariables) {
            writer.println("  " + globalVar + " resq 1 ; Puntero global para " + globalVar);
        }
    }

    private void escribirSeccionTexto() {
        writer.println("\nsection .text");

        if (helpersRequeridos.contains("PRINT_STRING")) {
            writer.println("_print:");
            writer.println("  push rbp");
            writer.println("  mov rbp, rsp");
            writer.println("  sub rsp, 32");
            writer.println("  mov rdx, rcx");
            writer.println("  lea rcx, [rel fmt_str]");
            writer.println("  call printf");
            writer.println("  xor rcx, rcx  ; Argumento NULL (o 0) para stdout");
            writer.println("  call fflush");
            writer.println("  mov rsp, rbp");
            writer.println("  pop rbp");
            writer.println("  ret");
        }

        if (helpersRequeridos.contains("PRINT_INT")) {
            writer.println("_print_int:");
            writer.println("  push rbp");
            writer.println("  mov rbp, rsp");
            writer.println("  sub rsp, 32");
            writer.println("  mov rdx, rcx");
            writer.println("  lea rcx, [rel fmt_int]");
            writer.println("  call printf");
            writer.println("  xor rcx, rcx  ; Argumento NULL (o 0) para stdout");
            writer.println("  call fflush");
            writer.println("  mov rsp, rbp");
            writer.println("  pop rbp");
            writer.println("  ret");
        }

        if (helpersRequeridos.contains("PRINT_CHAR")) {
            writer.println("_print_char:");
            writer.println("  push rbp");
            writer.println("  mov rbp, rsp");
            writer.println("  sub rsp, 32");
            writer.println("  mov rdx, rcx");
            writer.println("  lea rcx, [rel fmt_char]");
            writer.println("  call printf");
            writer.println("  xor rcx, rcx  ; Argumento NULL (o 0) para stdout");
            writer.println("  call fflush");
            writer.println("  mov rsp, rbp");
            writer.println("  pop rbp");
            writer.println("  ret");
        }

        if (helpersRequeridos.contains("PRINT_BOOL")) {
            writer.println("_print_bool:");
            writer.println("  push rbp");
            writer.println("  mov rbp, rsp");
            writer.println("  sub rsp, 32");
            writer.println("  cmp rcx, 0");
            writer.println("  je .L_print_false");
            writer.println("  lea rcx, [rel fmt_bool_true]");
            writer.println("  jmp .L_print_bool_done");
            writer.println(".L_print_false:");
            writer.println("  lea rcx, [rel fmt_bool_false]");
            writer.println(".L_print_bool_done:");
            writer.println("  call _print ");
            writer.println("  mov rsp, rbp");
            writer.println("  pop rbp");
            writer.println("  ret");
        }

        if (helpersRequeridos.contains("PRINT_NL")) {
            writer.println("_print_nl:");
            writer.println("  push rbp");
            writer.println("  mov rbp, rsp");
            writer.println("  sub rsp, 32");
            writer.println("  lea rcx, [rel fmt_nl]");
            writer.println("  call printf");
            writer.println("  xor rcx, rcx  ; Argumento NULL (o 0) para stdout");
            writer.println("  call fflush");
            writer.println("  mov rsp, rbp");
            writer.println("  pop rbp");
            writer.println("  ret");
        }

        if (helpersRequeridos.contains("READ_INT")) {
            writer.println("_read_int:");
            writer.println("  push rbp");
            writer.println("  mov rbp, rsp");
            writer.println("  sub rsp, 32");
            writer.println("  mov rdx, rcx");
            writer.println("  lea rcx, [rel fmt_int]");
            writer.println("  call scanf");
            writer.println("  call _clear_stdin_buffer");
            writer.println("  mov rsp, rbp");
            writer.println("  pop rbp");
            writer.println("  ret");
        }

        if (helpersRequeridos.contains("READ_CHAR")) {
            writer.println("_read_char:");
            writer.println("  push rbp");
            writer.println("  mov rbp, rsp");
            writer.println("  sub rsp, 32");
            writer.println("  mov rdx, rcx ; Puntero a la variable");
            writer.println("  lea rcx, [rel fmt_read_char]");
            writer.println("  call scanf");
            writer.println("  call _clear_stdin_buffer");
            writer.println("  mov rsp, rbp");
            writer.println("  pop rbp");
            writer.println("  ret");
        }

        if (helpersRequeridos.contains("READ_BOOL")) {
            writer.println("_read_bool:");
            writer.println("  push rbp");
            writer.println("  mov rbp, rsp");
            writer.println("  push r12");
            writer.println("  sub rsp, 32");
            writer.println("  mov r12, rcx");
            writer.println("  lea rdx, [rel int_buffer] ; Puntero a buffer temporal seguro");
            writer.println("  lea rcx, [rel fmt_int] ; Leer como int");
            writer.println("  call scanf");
            writer.println("  call _clear_stdin_buffer");
            writer.println("  ");
            writer.println("  movsx rax, dword [rel int_buffer]");
            writer.println("  cmp rax, 0");
            writer.println("  jne .L_read_bool_true");
            writer.println("  mov byte [r12], 0 ");
            writer.println("  jmp .L_read_bool_done");
            writer.println(".L_read_bool_true:");
            writer.println("  mov byte [r12], 1 ");
            writer.println(".L_read_bool_done:");
            writer.println("  add rsp, 32");
            writer.println("  pop r12");
            writer.println("  pop rbp");
            writer.println("  ret");
        }

        if (helpersRequeridos.contains("READ_STRING")) {
            writer.println("_read_string:");
            writer.println("  push rbp");
            writer.println("  mov rbp, rsp");
            writer.println("  push rbx");
            writer.println("  push r12");
            writer.println("  push r13");
            writer.println("  sub rsp, 40");
            writer.println("  ; --- Limpiar str_buffer (256 bytes) ---");
            writer.println("  lea rdi, [rel str_buffer]");
            writer.println("  mov rcx, 256 / 8");
            writer.println("  xor rax, rax");
            writer.println("  rep stosq");
            writer.println("  ; --- Buffer limpiado ---");
            writer.println("  lea r12, [rel str_buffer] ; r12 = puntero actual en buffer");
            writer.println("  lea r13, [rel str_buffer + 255] ; r13 = puntero al último byte posible (para null)");
            writer.println(".L_read_string_skip_nl:");
            writer.println("  call getchar          ; Leer primer caracter");
            writer.println("  cmp rax, 10           ; Es newline?");
            writer.println("  je .L_read_string_skip_nl ; Si es, ignorar y leer otro");
            writer.println("  cmp rax, -1           ; Es EOF?");
            writer.println("  je .L_read_char_done  ; Si sí, terminar (buffer vacío)");
            writer.println("  cmp r12, r13          ; ¿Ya estamos en el límite (raro, pero posible si buffer=1)?");
            writer.println("  jae .L_read_char_loop ; Si sí, saltar la primera escritura");
            writer.println("  mov [r12], al         ; Guardar el primer caracter");
            writer.println("  inc r12               ; Avanzar puntero");
            writer.println(".L_read_char_loop:");
            writer.println("  call getchar          ; Leer SIGUIENTE caracter en al/rax");
            writer.println("  cmp rax, 10           ; Es newline?");
            writer.println("  je .L_read_char_done  ; Si sí, terminar bucle");
            writer.println("  cmp rax, -1           ; Es EOF (end-of-file)?");
            writer.println("  je .L_read_char_done  ; Si sí, terminar bucle");
            writer.println("  cmp r12, r13          ; ¿Hemos llegado al final del buffer (dejando espacio para null)?");
            writer.println("  jae .L_read_char_loop ; Si sí, no guardar más, solo seguir consumiendo hasta \\n");
            writer.println("  mov [r12], al         ; Guardar caracter (byte bajo de rax)");
            writer.println("  inc r12               ; Avanzar puntero del buffer");
            writer.println("  jmp .L_read_char_loop ; Leer siguiente caracter");
            writer.println(".L_read_char_done:");
            writer.println("  mov byte [r12], 0     ; Añadir null terminador en la posición actual");
            writer.println("  lea rcx, [rel str_buffer] ; Medir longitud");
            writer.println("  call strlen           ; Usa shadow space");
            writer.println("  inc rax               ; Malloc (rax = len) +1 para null");
            writer.println("  mov rcx, rax          ; Tamaño para malloc");
            writer.println("  call malloc           ; Usa shadow space");
            writer.println("  ; Copiar de str_buffer a new_ptr usando sprintf");
            writer.println("  mov rbx, rax            ; GUARDAR new_ptr en RBX temporalmente");
            writer.println("  mov rcx, rbx            ; Arg 1 = new_ptr (destino)");
            writer.println("  lea rdx, [rel fmt_str] ; Arg 2 = \"%s\"");
            writer.println("  lea r8, [rel str_buffer] ; Arg 3 = str_buffer (fuente)");
            writer.println("  mov rax, 0            ; ");
            writer.println("  call sprintf          ; Usa shadow space");
            writer.println("  mov rax, rbx            ; RESTAURAR new_ptr desde RBX a RAX (valor de retorno)");
            writer.println("  add rsp, 40           ; Limpiar shadow space y alineación");
            writer.println("  pop r13               ; RESTAURAR R13");
            writer.println("  pop r12               ; RESTAURAR R12");
            writer.println("  pop rbx               ; RESTAURAR RBX");
            writer.println("  pop rbp");
            writer.println("  ret");
        }

        if (helpersRequeridos.contains("READ_FLOAT")) {
            writer.println("_read_float:");
            writer.println("  push rbp");
            writer.println("  mov rbp, rsp");
            writer.println("  sub rsp, 32");
            writer.println("  mov rdx, rcx");
            writer.println("  lea rcx, [rel fmt_read_float]");
            writer.println("  call scanf");
            writer.println("  call _clear_stdin_buffer");
            writer.println("  mov rsp, rbp");
            writer.println("  pop rbp");
            writer.println("  ret");
        }

        if (helpersRequeridos.contains("PRINT_FLOAT")) {
            writer.println("_print_float:");
            writer.println("  push rbp");
            writer.println("  mov rbp, rsp");
            writer.println("  sub rsp, 32");
            writer.println("  movq xmm1, rcx      ; Argumento 2 (float) va en XMM1");
            writer.println("  mov rdx, rcx        ; Argumento 2 (int bits) va en RDX");
            writer.println("  lea rcx, [rel fmt_print_float]");
            writer.println("  mov rax, 1          ; Indicar que hay 1 argumento en XMM");
            writer.println("  call printf");
            writer.println("  mov rsp, rbp");
            writer.println("  pop rbp");
            writer.println("  ret");
        }

        if (helpersRequeridos.contains("FLOAT_TO_STR")) {
            writer.println("_float_to_str:");
            writer.println("  push rbp");
            writer.println("  mov rbp, rsp");
            writer.println("  sub rsp, 32");
            writer.println("  mov r8, rcx");
            writer.println("  movq xmm2, rcx");
            writer.println("  lea rcx, [rel int_buffer]");
            writer.println("  lea rdx, [rel fmt_float_to_str]");
            writer.println("  mov rax, 1          ; 1 arg float (en XMM2)");
            writer.println("  call sprintf");
            writer.println("  lea rax, [rel int_buffer]");
            writer.println("  mov rsp, rbp");
            writer.println("  pop rbp");
            writer.println("  ret");
        }

        if (helpersRequeridos.contains("INT_TO_STR")) {
            writer.println("_int_to_str:");
            writer.println("  push rbp");
            writer.println("  mov rbp, rsp");
            writer.println("  sub rsp, 32");
            writer.println("  mov r8, rcx");
            writer.println("  lea rcx, [rel int_buffer]");
            writer.println("  lea rdx, [rel fmt_int_to_str]");
            writer.println("  mov rax, 0            ; 0 args float");
            writer.println("  call sprintf");
            writer.println("  lea rax, [rel int_buffer]");
            writer.println("  mov rsp, rbp");
            writer.println("  pop rbp");
            writer.println("  ret");
        }

        if (helpersRequeridos.contains("CLEAR_STDIN")) {
            writer.println("; _clear_stdin_buffer (Limpia stdin hasta \\n)");
            writer.println("_clear_stdin_buffer:");
            writer.println("  push rbp");
            writer.println("  mov rbp, rsp");
            writer.println("  sub rsp, 32    ; Shadow space + Alineación");
            writer.println(".L_clear_loop:");
            writer.println("  call getchar");
            writer.println("  cmp rax, 10");
            writer.println("  je .L_clear_done");
            writer.println("  cmp rax, -1");
            writer.println("  je .L_clear_done");
            writer.println("  jmp .L_clear_loop");
            writer.println(".L_clear_done:");
            writer.println("  mov rsp, rbp");
            writer.println("  pop rbp");
            writer.println("  ret");
        }

        if (helpersRequeridos.contains("BOOL_TO_STR")) {
            writer.println("; _bool_to_str");
            writer.println("_bool_to_str:");
            writer.println("  push rbp");
            writer.println("  mov rbp, rsp");
            writer.println("  cmp rcx, 0");
            writer.println("  je .L_bool_to_str_false");
            writer.println("  lea rax, [rel fmt_bool_true]  ; Puntero a \"true\"");
            writer.println("  jmp .L_bool_to_str_done");
            writer.println(".L_bool_to_str_false:");
            writer.println("  lea rax, [rel fmt_bool_false] ; Puntero a \"false\"");
            writer.println(".L_bool_to_str_done:");
            writer.println("  mov rsp, rbp");
            writer.println("  pop rbp");
            writer.println("  ret");
        }

        if (helpersRequeridos.contains("CHAR_TO_STR")) {
            writer.println("; _char_to_str");
            writer.println("_char_to_str:");
            writer.println("  push rbp");
            writer.println("  mov rbp, rsp");
            writer.println("  sub rsp, 32               ; Shadow space + Alineación");
            writer.println("  lea rax, [rel int_buffer]");
            writer.println("  mov [rax], cl");
            writer.println("  mov byte [rax + 1], 0");
            writer.println("  mov rsp, rbp");
            writer.println("  pop rbp");
            writer.println("  ret");
        }

        if (helpersRequeridos.contains("ERROR_FATAL")) {
            writer.println("\n_error_fatal:");
            writer.println("  push rbp");
            writer.println("  mov rbp, rsp");
            writer.println("  sub rsp, 32       ; Shadow space");
            writer.println("  mov rdx, rcx      ; Arg 2: El puntero al msg de error (que venía en RCX)");
            writer.println("  lea rcx, [rel fmt_str] ; Arg 1: El formato \"%s\"");
            writer.println("  call printf       ; Imprimir el mensaje de error");
            writer.println("  call _print_nl    ; Imprimir un salto de línea");
            writer.println("  mov rcx, 1        ; Código de error 1 (indicando falla)");
            writer.println("  call exit         ; Salir del programa (no retorna)");
        }

        if (helpersRequeridos.contains("ERROR_DIV_CERO")) {
            writer.println("\nL_error_division_por_cero: ; (Handler de error global)");
            writer.println("  lea rcx, [rel err_div_cero]");
            writer.println("  jmp _error_fatal  ; Reutilizar el helper fatal");
        }

        if (helpersRequeridos.contains("ERROR_INDICE_FUERA_RANGO")) {
            writer.println("\nL_error_indice_fuera_rango: ; (Handler de error global)");
            writer.println("  lea rcx, [rel err_indice_fuera_rango]");
            writer.println("  jmp _error_fatal  ; Reutilizar el helper fatal");
        }
    }

    private int calcularOffsets(List<Instruccion> instrucciones) {
        this.offsetsVariables = new HashMap<>();
        int maxOffsetNegativo = 0;
        List<String> sortedVarsLog = new ArrayList<>();

        for (JCSharp.Simbolo s : this.tablaSimbolos.values()) {
            if (s.ambito.equals(this.funcActualNombre)) {
                this.offsetsVariables.put(s.nombre, s.offset);
                sortedVarsLog.add(s.nombre + " (offset: " + s.offset + ")");
                if (s.offset < maxOffsetNegativo) {
                    maxOffsetNegativo = s.offset;
                }
            }
        }

        int offsetBase = (maxOffsetNegativo == 0) ? -56 : maxOffsetNegativo;
        int offsetActual = offsetBase - 8;

        Set<String> temporalesEncontrados = new HashSet<>();

        Consumer<String> addTemporal = (operando) -> {
            if (operando == null)
                return;

            if (operando.matches("t\\d+")) {
                temporalesEncontrados.add(operando);
            }

            if (operando.startsWith("(") || operando.startsWith("*(")) {
                String indexStr = operando.replaceAll("[^0-9]", "");
                if (!indexStr.isEmpty()) {
                    temporalesEncontrados.add("t" + indexStr);
                }
            }
        };

        for (Instruccion i : instrucciones) {
            addTemporal.accept(i.operando1);
            addTemporal.accept(i.operando2);
            if (i.indiceOriginal != -1) {
                temporalesEncontrados.add("t" + i.indiceOriginal);
            }
        }
        List<String> temporales = new ArrayList<>(temporalesEncontrados);
        Collections.sort(temporales);

        for (String tempVarName : temporales) {
            if (!this.offsetsVariables.containsKey(tempVarName)) {
                this.offsetsVariables.put(tempVarName, offsetActual);
                offsetActual -= 8;
            }
        }

        int sizeLocalsAndTemps;
        if (offsetActual == (offsetBase - 8)) {
            if (maxOffsetNegativo == 0) {
                sizeLocalsAndTemps = 0;
            } else {
                sizeLocalsAndTemps = Math.abs(maxOffsetNegativo);
            }
        } else {
            sizeLocalsAndTemps = Math.abs(offsetActual + 8);
        }

        int requiredSpaceBelowRBP = Math.max(sizeLocalsAndTemps, 0) + 32;
        int stackSizeToAllocate = requiredSpaceBelowRBP;

        if (stackSizeToAllocate % 16 != 0) {

            stackSizeToAllocate = (stackSizeToAllocate + 15) & ~15;
        }

        return stackSizeToAllocate;
    }

    private void compilarFuncion(String nombre, List<Instruccion> instrucciones) {
        writer.println("\n; Función: " + nombre + "");
        writer.println("_" + nombre + ":");
        writer.println("  push rbp");
        writer.println("  mov rbp, rsp");
        writer.println("  push rbx");
        writer.println("  push rsi");
        writer.println("  push rdi");
        writer.println("  push r12");
        writer.println("  push r13");
        writer.println("  push r14");
        writer.println("  push r15");
        writer.println("  sub rsp, 8 ; Relleno para alinear la pila a 16 bytes (7 pushes + 8 bytes = 64)");

        this.funcActualNombre = "_" + nombre;
        this.stackSizeActual = calcularOffsets(instrucciones);
        // this.tempTypes = new HashMap<>();
        this.regAllocator = new RegisterAllocator(this.offsetsVariables, this.tempTypes);

        writer.println("  sub rsp, " + this.stackSizeActual);

        writer.println("  ; Carga de parámetros");
        for (Instruccion i : instrucciones) {
            if ("param_load".equals(i.operador)) {
                try {
                    String varDest = i.operando1;
                    int paramIndex = Integer.parseInt(i.operando2) - 1;

                    JCSharp.Simbolo simbolo = tablaSimbolos.get(varDest);
                    if (simbolo == null) {
                        writer.println("  ; ERROR: param_load para variable sin símbolo: " + varDest);
                        continue;
                    }
                    String stackDest = "[rbp + " + simbolo.offset + "]";

                    String regArgOriginal = (paramIndex < 4) ? REGISTROS_ARGS[paramIndex] : "rax";
                    String regFuente = regArgOriginal;
                    String instruccionAlmacen = "mov";
                    String tipoAlmacen = "qword";

                    switch (simbolo.tipoDato) {
                        case JCSharp.TOK_DATO_FLOTANTE:
                        case JCSharp.TOK_DATO_CADENA:
                        case JCSharp.TOK_DATO_ENTERO:
                        default:
                            tipoAlmacen = "qword";
                            regFuente = regArgOriginal;
                            break;
                        case JCSharp.TOK_DATO_CARACTER:
                        case JCSharp.TOK_DATO_BOOLEANO:
                            tipoAlmacen = "byte";
                            regFuente = get8BitRegisterName(regArgOriginal);
                            break;
                    }

                    if (paramIndex < 4) {

                        writer.println(
                                "  " + instruccionAlmacen + " " + tipoAlmacen + " " + stackDest + ", " + regFuente);
                    } else {

                        int offsetDesdeRBP = 16 + (8 * 7) + ((paramIndex - 4) * 8);
                        writer.println("  mov rax, [rbp + " + offsetDesdeRBP + "]");

                        writer.println(
                                "  " + instruccionAlmacen + " " + tipoAlmacen + " " + stackDest + ", " + regFuente);
                    }

                } catch (Exception e) {
                    writer.println("  ; ERROR: param_load malformado: " + i.operando1 + ", " + i.operando2);
                }
            }
        }
        writer.println("  ; Fin carga de parámetros");

        for (int idx = 0; idx < instrucciones.size(); idx++) {
            if (!"param_load".equals(instrucciones.get(idx).operador)) {
                traducirInstruccion(instrucciones.get(idx), instrucciones, idx);
            }
        }

        writer.println(".L_" + this.funcActualNombre + "_end:");
        writer.println("  add rsp, " + this.stackSizeActual);
        writer.println("  add rsp, 8 ; Quitar relleno de alineación");
        writer.println("  pop r15");
        writer.println("  pop r14");
        writer.println("  pop r13");
        writer.println("  pop r12");
        writer.println("  pop rdi");
        writer.println("  pop rsi");
        writer.println("  pop rbx");
        writer.println("  pop rbp");
        writer.println("  ret");
    }

    private void compilarMain() {
        writer.println("\n; ---------- Main ---------- ");
        writer.println("main:");
        writer.println("  push rbp");
        writer.println("  mov rbp, rsp");
        writer.println("  push rbx");
        writer.println("  push rsi");
        writer.println("  push rdi");
        writer.println("  push r12");
        writer.println("  push r13");
        writer.println("  push r14");
        writer.println("  push r15");
        writer.println("  sub rsp, 8 ; Relleno para alinear la pila (7 pushes + 8 bytes = 64)");

        this.funcActualNombre = "main";
        this.stackSizeActual = calcularOffsets(instruccionesGlobales);
        // this.tempTypes = new HashMap<>();
        this.regAllocator = new RegisterAllocator(this.offsetsVariables, this.tempTypes);

        writer.println("  sub rsp, " + this.stackSizeActual);

        writer.println("\n  ; Configurar CHCP a UTF-8 para acentos");
        writer.println("  lea rcx, [rel chcp_cmd]");
        writer.println("  call system");
        regAllocator.invalidateCallerSavedRegisters();

        writer.println("  xor rcx, rcx");
        writer.println("  call fflush");
        regAllocator.invalidateCallerSavedRegisters();

        for (int idx = 0; idx < instruccionesGlobales.size(); idx++) {
            traducirInstruccion(instruccionesGlobales.get(idx), instruccionesGlobales, idx);
        }

        writer.println("\n.L_main_end:");

        writer.println("  ; --- Pausa antes de salir ---");
        writer.println("  call _print_nl");
        writer.println("  lea rcx, [rel prompt_pausa]");
        writer.println("  call printf");
        writer.println("  call getchar");

        writer.println("  add rsp, 8 ; Quitar relleno de alineación");
        writer.println("  add rsp, " + this.stackSizeActual);
        writer.println("  pop r15");
        writer.println("  pop r14");
        writer.println("  pop r13");
        writer.println("  pop r12");
        writer.println("  pop rdi");
        writer.println("  pop rsi");
        writer.println("  pop rbx");
        writer.println("  pop rbp");
        writer.println("  xor rcx, rcx");
        writer.println("  call exit");
    }

    private String getOperandRegister(String operando, Set<String> excluir) {
        if (operando == null) {
            writer.println("  ; ERROR INTERNO: Operando nulo en getOperandRegister");
            writer.println("  mov rax, 0 ; Fallback seguro");
            return "rax";
        }

        if (esLiteral(operando) || esVariable(operando)) {

            return regAllocator.getRegister(operando, excluir);
        }

        if (operando.startsWith("*")) {

            String operandoDireccion = operando.substring(operando.indexOf("(") + 1, operando.lastIndexOf(")")).trim();
            String addrVar;
            if (operandoDireccion.matches("\\d+")) {
                addrVar = "t" + operandoDireccion;
            } else {
                addrVar = operandoDireccion;
            }

            String regAddr = regAllocator.getRegister(addrVar, excluir);

            Set<String> excluirDest = new HashSet<>();
            if (excluir != null) {
                excluirDest.addAll(excluir);
            }
            excluirDest.add(regAddr);
            String regDest = regAllocator.encontrarRegistroLibre(excluirDest);

            String typeStr = tempTypes.get(addrVar);
            String baseType = "int";

            if (typeStr == null && esArreglo(addrVar)) {
                JCSharp.ArregloSimbolo arrSim = tablaArreglos.get(addrVar);
                if (arrSim != null) {
                    baseType = tipoEnteroAString(arrSim.tipoDato);
                }
            } else if (typeStr != null && typeStr.startsWith("pointer_")) {
                baseType = typeStr.substring(8);
            } else if (typeStr != null) {
                writer.println("  ; ADVERTENCIA: Variable '" + addrVar + "' usada como puntero, pero su tipo es '"
                        + typeStr + "'. Asumiendo pointer_int.");
            }

            writer.println(
                    "  ; -> Leyendo (indirección) tipo '" + baseType + "' desde [" + regAddr + "] en " + regDest);

            switch (baseType) {
                case "float":
                case "string":
                    writer.println("  mov " + regDest + ", qword [" + regAddr + "]");
                    break;
                case "char":
                case "bool":
                    writer.println("  movzx " + regDest + ", byte [" + regAddr + "]");
                    break;
                case "int":
                default:
                    writer.println("  movsx " + regDest + ", dword [" + regAddr + "]");
                    break;
            }
            return regDest;
        }

        if (operando.startsWith("(")) {

            String tempVarName = "t" + operando.replaceAll("[() ]", "");

            return regAllocator.getRegister(tempVarName, excluir);
        }

        writer.println("  ; ERROR INTERNO: Tipo de operando no reconocido en getOperandRegister: " + operando);
        writer.println("  mov rax, 0 ; Fallback seguro");
        return "rax";
    }

    private String getOperandAsString(String operando) {
        int opType = getOperandType(operando);

        if (opType == JCSharp.TOK_DATO_CADENA) {
            return getOperandRegister(operando, null);
        }

        String conversionHelper = "_int_to_str";
        if (opType == JCSharp.TOK_DATO_CARACTER) {
            conversionHelper = "_char_to_str";
        } else if (opType == JCSharp.TOK_DATO_BOOLEANO) {
            conversionHelper = "_bool_to_str";
        } else if (opType == JCSharp.TOK_DATO_FLOTANTE) {
            conversionHelper = "_float_to_str";
        }

        String regVal = getOperandRegister(operando, null);
        writer.println("  ; Convertir operando '" + operando + "' (tipo " + opType + ") a string");
        writer.println("  mov rcx, " + regVal);
        writer.println("  call " + conversionHelper);
        regAllocator.invalidateCallerSavedRegisters();

        if (esVariable(operando)) {
            regAllocator.invalidateVariable(operando);
        } else if (regVal != null && !regVal.equals("rax")
                && java.util.Arrays.asList(REGISTROS_DISPONIBLES).contains(regVal)) {
            regAllocator.freeTempRegister(regVal);
        }
        String regStrPtr = regAllocator.encontrarRegistroLibre(Collections.singleton("rax"));
        writer.println("  mov " + regStrPtr + ", rax");
        return regStrPtr;
    }

    private void traducirInstruccion(Instruccion i, List<Instruccion> listaInstrucciones, int indiceActual) {
        if (i == null) {
            writer.println("  ; ERROR INTERNO: Se encontró instrucción null en traducirInstruccion");
            return;
        }
        if (i.esEtiqueta) {
            writer.println("." + i.etiquetaNombre + ":");
            regAllocator.limpiarRegistros();
            return;
        }
        if (i.operador == null) {
            writer.println("  ; ERROR INTERNO: Instrucción con operador null: idx=" + i.indiceOriginal);
            return;
        }

        String op1Str = i.operando1 != null ? i.operando1 : "-";
        String op2Str = i.operando2 != null ? i.operando2 : "-";
        writer.println(
                "\n  ; " + String.format("(%d) %s, %s, %s", i.indiceOriginal, i.operador, op1Str, op2Str) + " ");

        String reg1 = null, reg2 = null, regDest = null;
        String tempVarName = "t" + i.indiceOriginal;

        boolean defineTemp = i.indiceOriginal != -1
                && !esInstruccionCritica(i)
                && !esOperadorQueDefineOp1(i.operador)
                && !"CALL".equals(i.operador);

        if (i.operador.equals("neg") || i.operador.equals("&&") || i.operador.equals("CONCAT")) {
            defineTemp = true;
        }

        if (defineTemp) {
            if (!offsetsVariables.containsKey(tempVarName)) {
                writer.println(
                        "  ; ERROR INTERNO: Temporal '" + tempVarName + "' usado como destino sin offset asignado.");
                return;
            }
            regDest = regAllocator.getRegisterDestino(tempVarName);
        }

        switch (i.operador) {
            case "=":
                if (i.operando1 == null || i.operando2 == null) {
                    writer.println("  ; ERROR: Operando nulo para =");
                    break;
                }
                String fuente = i.operando2;
                String destino = i.operando1;

                reg1 = getOperandRegister(fuente, null);

                if (destino.startsWith("*")) {

                    String operandoDireccion = destino.substring(destino.indexOf("(") + 1, destino.lastIndexOf(")"))
                            .trim();
                    String addrVar;
                    if (operandoDireccion.matches("\\d+")) {
                        addrVar = "t" + operandoDireccion;
                    } else {
                        addrVar = operandoDireccion;
                    }

                    Set<String> excluirReg1 = new HashSet<>();
                    if (reg1 != null) {
                        excluirReg1.add(reg1);
                    }

                    String regAddr = regAllocator.getRegister(addrVar, excluirReg1);

                    String typeStr = tempTypes.get(addrVar);
                    String baseType = "int";

                    if (typeStr == null && esArreglo(addrVar)) {
                        JCSharp.ArregloSimbolo arrSim = tablaArreglos.get(addrVar);
                        if (arrSim != null) {
                            baseType = tipoEnteroAString(arrSim.tipoDato);
                        }
                    } else if (typeStr != null && typeStr.startsWith("pointer_")) {
                        baseType = typeStr.substring(8);
                    } else if (typeStr != null) {
                        writer.println("  ; ADVERTENCIA: Variable '" + addrVar
                                + "' usada como puntero, pero su tipo es '" + typeStr + "'.");
                    }

                    writer.println("  ; -> Escribiendo (arreglo) tipo '" + baseType + "' desde " + reg1 + " en ["
                            + regAddr + "]");

                    switch (baseType) {
                        case "float":
                        case "string":
                            writer.println("  mov qword [" + regAddr + "], " + reg1);
                            break;
                        case "char":
                        case "bool":
                            String reg8bitSource = get8BitRegisterName(reg1);
                            writer.println("  mov byte [" + regAddr + "], " + reg8bitSource);
                            break;
                        case "int":
                        default:
                            String reg32bitSource = get32BitRegisterName(reg1);
                            writer.println("  mov dword [" + regAddr + "], " + reg32bitSource);
                            break;
                    }

                } else if (esVariable(destino)) {

                    int tipoFuenteInt = getOperandType(fuente);
                    String tipoDestStr = tipoEnteroAString(tipoFuenteInt);
                    if (tipoFuenteInt == -999) {
                        String tipoFuenteTemporal = tempTypes.get(fuente.replaceAll("[() ]", "t"));
                        if (tipoFuenteTemporal != null) {
                            tipoDestStr = tipoFuenteTemporal;
                        }
                    }
                    if (tipoDestStr != null) {
                        tempTypes.put(destino, tipoDestStr);
                    } else {
                        writer.println("  ; ADVERTENCIA: No se pudo determinar el tipo de la fuente '" + fuente
                                + "' para propagar a '" + destino + "'");
                    }

                    regDest = regAllocator.getRegisterDestino(destino);

                    if (!regDest.equals(reg1)) {
                        writer.println("  mov " + regDest + ", " + reg1);
                    }

                    regAllocator.writeBackVariable(destino, regDest);

                } else {
                    writer.println("  ; ERROR: Destino desconocido para =: " + destino);
                }
                break;
            case "+":
            case "-":
            case "*":
            case "/":
            case "%":
                if (i.operando1 == null || i.operando2 == null) {
                    writer.println("  ; ERROR: Operando nulo para " + i.operador);
                    break;
                }

                int tipo1 = getOperandType(i.operando1);
                int tipo2 = getOperandType(i.operando2);

                boolean isPtr1 = esArreglo(i.operando1) || isPointerTemporal(i.operando1);
                boolean isPtr2 = esArreglo(i.operando2) || isPointerTemporal(i.operando2);
                boolean isInt1 = (tipo1 == JCSharp.TOK_DATO_ENTERO);
                boolean isInt2 = (tipo2 == JCSharp.TOK_DATO_ENTERO);

                boolean esAritmeticaPuntero = (isPtr1 && isInt2) || (isInt1 && isPtr2);

                boolean esFloat = !esAritmeticaPuntero &&
                        (tipo1 == JCSharp.TOK_DATO_FLOTANTE || tipo2 == JCSharp.TOK_DATO_FLOTANTE);

                if (defineTemp) {

                    String tipoResultado;
                    if (esAritmeticaPuntero) {
                        String punteroOp = isPtr1 ? i.operando1 : i.operando2;
                        String tipoBase = "int";

                        if (esArreglo(punteroOp)) {
                            JCSharp.ArregloSimbolo arrSim = tablaArreglos.get(punteroOp);
                            if (arrSim != null) {
                                tipoBase = tipoEnteroAString(arrSim.tipoDato);
                            }
                        } else {
                            String tempTipo = tempTypes.get(punteroOp.replaceAll("[() ]", "t"));
                            if (tempTipo != null && tempTipo.startsWith("pointer_")) {
                                tipoBase = tempTipo.substring(8);
                            }
                        }
                        tipoResultado = "pointer_" + tipoBase;

                    } else if (esFloat) {
                        tipoResultado = "float";
                    } else {
                        tipoResultado = "int";
                    }
                    tempTypes.put(tempVarName, tipoResultado);
                }

                Set<String> excluirRegs = new HashSet<>();

                String regDestGPR = (regDest != null) ? regDest
                        : regAllocator.getRegisterDestino(tempVarName, excluirRegs);

                excluirRegs.add(regDestGPR);

                if (esFloat) {

                    Set<String> excluirOp1 = new HashSet<>(excluirRegs);
                    excluirOp1.addAll(Arrays.asList("rax", "r10", "r11", "rdx"));
                    reg1 = getOperandRegister(i.operando1, excluirOp1);

                    if (tipo1 == JCSharp.TOK_DATO_FLOTANTE) {
                        writer.println("  movq xmm0, " + reg1 + " ; Op1: Cargar float");
                    } else {
                        writer.println("  cvtsi2sd xmm0, " + reg1 + " ; Op1: Convertir int a float");
                    }

                    Set<String> excluirOp2 = new HashSet<>(excluirOp1);
                    excluirOp2.add(reg1);

                    reg2 = getOperandRegister(i.operando2, excluirOp2);

                    if (tipo2 == JCSharp.TOK_DATO_FLOTANTE) {
                        writer.println("  movq xmm1, " + reg2 + " ; Op2: Cargar float");
                    } else {
                        writer.println("  cvtsi2sd xmm1, " + reg2 + " ; Op2: Convertir int a float");
                    }

                    String opAsmFloat = "addsd";
                    switch (i.operador) {
                        case "-":
                            opAsmFloat = "subsd";
                            break;
                        case "*":
                            opAsmFloat = "mulsd";
                            break;
                        case "/":
                            opAsmFloat = "divsd";
                            break;
                    }

                    writer.println("  " + opAsmFloat + " xmm0, xmm1");

                    writer.println("  movq " + regDestGPR + ", xmm0 ; Mover resultado a registro destino");

                } else {

                    if (i.operador.equals("/") || i.operador.equals("%")) {

                        reg1 = getOperandRegister(i.operando1, null);
                        if (!"rax".equals(reg1)) {
                            writer.println("  mov rax, " + reg1);

                            String varEnReg1 = regAllocator.registroOcupadoPor.get(reg1);
                            if (varEnReg1 != null) {

                                regAllocator.invalidateVariable(varEnReg1);
                            }

                            String varEnRaxPreMov = regAllocator.registroOcupadoPor.get("rax");
                            if (varEnRaxPreMov != null) {
                                regAllocator.invalidateVariable(varEnRaxPreMov);
                            }
                        }
                        excluirRegs.add("rax");
                        excluirRegs.add("rdx");

                        reg2 = getOperandRegister(i.operando2, excluirRegs);
                        String regDivisor = reg2;
                        excluirRegs.add(regDivisor);

                        if (regDest == null) {
                            regDest = regDestGPR;
                        } else {
                            regDestGPR = regDest;
                        }

                        writer.println("  ; Verificacion de division por cero");
                        writer.println("  cmp " + regDivisor + ", 0");
                        writer.println("  je L_error_division_por_cero ; (Salto a handler de error global)");

                        writer.println("  cqo");
                        writer.println("  idiv " + regDivisor);

                        String varEnRax = regAllocator.registroOcupadoPor.get("rax");
                        String varEnRdx = regAllocator.registroOcupadoPor.get("rdx");
                        if (varEnRax != null)
                            regAllocator.invalidateVariable(varEnRax);
                        if (varEnRdx != null)
                            regAllocator.invalidateVariable(varEnRdx);

                        String regFuente = i.operador.equals("/") ? "rax" : "rdx";
                        writer.println("  mov " + regDestGPR + ", " + regFuente);

                    } else {

                        String opAsmArith = i.operador.equals("+") ? "add" : "sub";

                        reg1 = getOperandRegister(i.operando1, excluirRegs);

                        Set<String> excluirReg1 = new HashSet<>(excluirRegs);
                        excluirReg1.add(reg1);
                        reg2 = getOperandRegister(i.operando2, excluirReg1);

                        if (i.operador.equals("*")) {
                            writer.println("  mov " + regDestGPR + ", " + reg1);
                            writer.println("  imul " + regDestGPR + ", " + reg2);
                        } else {
                            writer.println("  mov " + regDestGPR + ", " + reg1);
                            writer.println("  " + opAsmArith + " " + regDestGPR + ", " + reg2);
                        }
                    }
                }

                if (!esFloat && !(i.operador.equals("/") || i.operador.equals("%"))) {

                    if (esVariable(i.operando1) && reg1 != null && reg1.equals(regDestGPR)) {

                        regAllocator.invalidateVariable(i.operando1);
                    }
                    if (esVariable(i.operando2) && reg2 != null && reg2.equals(regDestGPR)) {

                        regAllocator.invalidateVariable(i.operando2);
                    }
                }
                break;
            case "CHECK_BOUNDS":
                if (i.operando1 == null || i.operando2 == null) {
                    writer.println("  ; ERROR: Operando nulo para CHECK_BOUNDS");
                    break;
                }

                reg1 = getOperandRegister(i.operando1, null);

                Set<String> excluirReg1 = new HashSet<>();
                excluirReg1.add(reg1);
                reg2 = getOperandRegister(i.operando2, excluirReg1);

                writer.println(
                        "  ; Verificacion de limites (Indice: " + i.operando1 + " <= " + i.operando2 + ")");

                writer.println("  cmp " + reg1 + ", 0");
                writer.println("  jl L_error_indice_fuera_rango  ; Saltar si (indice < 0)");

                writer.println("  cmp " + reg1 + ", " + reg2);
                writer.println("  jg L_error_indice_fuera_rango  ; Saltar si (indice > max)");

                writer.println("  ; Limites OK");
                break;
            case "neg":
                if (i.operando1 == null) {
                    writer.println("  ; ERROR: Operando nulo para neg");
                    break;
                }

                reg1 = getOperandRegister(i.operando1, null);

                if (regDest == null) {
                    regDest = regAllocator.getRegisterDestino(tempVarName);
                }
                if (!regDest.equals(reg1)) {
                    writer.println("  mov " + regDest + ", " + reg1);
                }
                writer.println("  neg " + regDest);
                if (defineTemp) {
                    tempTypes.put(tempVarName, "int");
                }
                break;

            case "&&":
                if (i.operando1 == null || i.operando2 == null) {
                    writer.println("  ; ERROR: Operando nulo para &&");
                    break;
                }

                Set<String> excluirOp1 = new HashSet<>();
                if (regDest != null)
                    excluirOp1.add(regDest);
                reg1 = getOperandRegister(i.operando1, excluirOp1);

                Set<String> excluirOp2 = new HashSet<>(excluirOp1);
                excluirOp2.add(reg1);
                reg2 = getOperandRegister(i.operando2, excluirOp2);

                if (regDest == null) {
                    regDest = regAllocator.getRegisterDestino(tempVarName);
                }
                writer.println("  cmp " + reg1 + ", 0");
                writer.println("  setne al");
                writer.println("  cmp " + reg2 + ", 0");
                writer.println("  setne bl");
                writer.println("  and al, bl");
                writer.println("  movzx " + regDest + ", al");
                if (defineTemp) {
                    tempTypes.put(tempVarName, "bool");

                }

                if (esVariable(i.operando1) && reg1 != null && reg1.equals(regDest)) {
                    regAllocator.invalidateVariable(i.operando1);
                }
                if (esVariable(i.operando2) && reg2 != null && reg2.equals(regDest)) {
                    regAllocator.invalidateVariable(i.operando2);
                }
                break;
            case "||":
                if (i.operando1 == null || i.operando2 == null) {
                    writer.println("  ; ERROR: Operando nulo para ||");
                    break;
                }

                Set<String> excluirOp1_or = new HashSet<>();
                if (regDest != null)
                    excluirOp1_or.add(regDest);
                reg1 = getOperandRegister(i.operando1, excluirOp1_or);

                Set<String> excluirOp2_or = new HashSet<>(excluirOp1_or);
                excluirOp2_or.add(reg1);
                reg2 = getOperandRegister(i.operando2, excluirOp2_or);

                if (regDest == null) {
                    regDest = regAllocator.getRegisterDestino(tempVarName);
                }

                writer.println("  cmp " + reg1 + ", 0");
                writer.println("  setne al  ; (AL = 1 si op1 != 0)");
                writer.println("  cmp " + reg2 + ", 0");
                writer.println("  setne bl  ; (BL = 1 si op2 != 0)");
                writer.println("  or al, bl   ; (AL = AL | BL)");
                writer.println("  movzx " + regDest + ", al ; Mover el resultado (0 o 1) a " + regDest);

                if (defineTemp) {
                    tempTypes.put(tempVarName, "bool");
                }

                if (esVariable(i.operando1) && reg1 != null && reg1.equals(regDest)) {
                    regAllocator.invalidateVariable(i.operando1);
                }
                if (esVariable(i.operando2) && reg2 != null && reg2.equals(regDest)) {
                    regAllocator.invalidateVariable(i.operando2);
                }
                break;
            case "NOT":
                if (i.operando1 == null) {
                    writer.println("  ; ERROR: Operando nulo para NOT");
                    break;
                }

                reg1 = getOperandRegister(i.operando1, null);

                if (regDest == null) {
                    regDest = regAllocator.getRegisterDestino(tempVarName);
                }

                writer.println("  cmp " + reg1 + ", 0");
                writer.println("  sete al");
                writer.println("  movzx " + regDest + ", al");

                if (defineTemp) {
                    tempTypes.put(tempVarName, "bool");
                }

                if (esVariable(i.operando1) && reg1 != null && reg1.equals(regDest)) {
                    regAllocator.invalidateVariable(i.operando1);
                }
                break;
            case "READ":
                if (i.operando1 == null) {
                    writer.println("  ; ERROR: Operando 1 nulo para READ");
                    break;
                }

                String varNombreRead = i.operando1;
                String funcionRead = "_read_int";
                String tipoTempRead = "int";

                if (esVariable(varNombreRead) && !esReferencia(varNombreRead)) {
                    JCSharp.Simbolo simbolo = this.tablaSimbolos.get(varNombreRead);
                    if (simbolo != null) {
                        switch (simbolo.tipoDato) {
                            case JCSharp.TOK_DATO_ENTERO:
                                funcionRead = "_read_int";
                                tipoTempRead = "int";
                                break;
                            case JCSharp.TOK_DATO_CADENA:
                                funcionRead = "_read_string";
                                tipoTempRead = "string";
                                break;
                            case JCSharp.TOK_DATO_CARACTER:
                                funcionRead = "_read_char";
                                tipoTempRead = "int";
                                break;
                            case JCSharp.TOK_DATO_BOOLEANO:
                                funcionRead = "_read_bool";
                                tipoTempRead = "int";
                                break;
                            case JCSharp.TOK_DATO_FLOTANTE:
                                funcionRead = "_read_float";
                                tipoTempRead = "float";
                                break;
                            default:
                                funcionRead = "_read_int";
                        }
                    } else {
                        writer.println("  ; ERROR: Símbolo '" + varNombreRead + "' no encontrado en tablaSimbolos.");

                    }
                } else if (esReferencia(varNombreRead)) {

                    String operandoDireccion = varNombreRead
                            .substring(varNombreRead.indexOf("(") + 1, varNombreRead.lastIndexOf(")")).trim();
                    String addrVar;
                    if (operandoDireccion.matches("\\d+")) {
                        addrVar = "t" + operandoDireccion;
                    } else {
                        addrVar = operandoDireccion;
                    }

                    String typeStr = tempTypes.get(addrVar);
                    String baseType = "int";

                    if (typeStr == null && esArreglo(addrVar)) {
                        JCSharp.ArregloSimbolo arrSim = tablaArreglos.get(addrVar);
                        if (arrSim != null) {
                            baseType = tipoEnteroAString(arrSim.tipoDato);
                        }
                    } else if (typeStr != null && typeStr.startsWith("pointer_")) {
                        baseType = typeStr.substring(8);
                    }

                    tipoTempRead = baseType;
                    funcionRead = "_read_int";

                    switch (baseType) {
                        case "int":
                            funcionRead = "_read_int";
                            break;
                        case "float":
                            funcionRead = "_read_float";
                            break;
                        case "string":
                            funcionRead = "_read_string";
                            break;
                        case "char":
                            funcionRead = "_read_char";
                            break;
                        case "bool":
                            funcionRead = "_read_bool";
                            break;
                        default:
                            funcionRead = "_read_int";
                    }
                }

                if (i.operando1.startsWith("*")) {

                    String operandoDireccion = i.operando1
                            .substring(i.operando1.indexOf("(") + 1, i.operando1.lastIndexOf(")")).trim();
                    String addrVar;
                    if (operandoDireccion.matches("\\d+")) {
                        addrVar = "t" + operandoDireccion;
                    } else {
                        addrVar = operandoDireccion;
                    }

                    writer.println("  xor rcx, rcx ; rcx = NULL para stdout");
                    writer.println("  call fflush");
                    regAllocator.invalidateCallerSavedRegisters();

                    String regAddr = regAllocator.getRegister(addrVar);

                    if (funcionRead.equals("_read_string")) {

                        writer.println("  call _read_string");
                        regAllocator.invalidateCallerSavedRegisters();

                        Set<String> excluirAddr = new HashSet<>();
                        excluirAddr.add(regAddr);
                        excluirAddr.add("rax");
                        String regTempSave = regAllocator.encontrarRegistroLibre(excluirAddr);

                        writer.println("  mov " + regTempSave + ", rax ; Salvar temporalmente el puntero de string");

                        String regDestAddr = regAllocator.getRegister(addrVar);

                        writer.println(
                                "  mov [" + regDestAddr + "], " + regTempSave
                                        + " ; Guardar el nuevo puntero de string en el arreglo");

                        regAllocator.freeTempRegister(regTempSave);

                    } else {

                        writer.println("  mov rcx, " + regAddr);
                        writer.println("  call " + funcionRead);
                        regAllocator.invalidateCallerSavedRegisters();
                    }

                } else if (esVariable(i.operando1)) {

                    writer.println("  ; Forzar vaciado de stdout antes de leer (para variable)");
                    writer.println("  xor rcx, rcx     ; Argumento NULL (o 0) para stdout");
                    writer.println("  call fflush");
                    regAllocator.invalidateCallerSavedRegisters();

                    // CORRECCIÓN: Manejo específico para variables GLOBALES en READ
                    if (globalVariables.contains(i.operando1)) {
                        if (funcionRead.equals("_read_string")) {
                            writer.println("  call _read_string");
                            regAllocator.invalidateCallerSavedRegisters();
                            writer.println("  mov [rel " + i.operando1 + "], rax ; Guardar puntero string en global");
                        } else {
                            // Para int, float, bool, char: pasamos la dirección de memoria global
                            writer.println("  lea rcx, [rel " + i.operando1 + "] ; Cargar dirección global");
                            writer.println("  call " + funcionRead);
                            regAllocator.invalidateCallerSavedRegisters();
                        }
                        regAllocator.invalidateVariable(i.operando1);

                    } else {
                        JCSharp.Simbolo simbolo = this.tablaSimbolos.get(varNombreRead);
                        Integer offsetInt = (simbolo != null) ? simbolo.offset : offsetsVariables.get(varNombreRead);

                        if (offsetInt == null) {
                            writer.println(
                                    "  ; ERROR INTERNO: Variable READ '" + i.operando1 + "' sin offset asignado.");
                            break;
                        }
                        int offset = offsetInt;

                        if (funcionRead.equals("_read_string")) {
                            writer.println("  call _read_string");
                            regAllocator.invalidateCallerSavedRegisters();
                            writer.println("  mov [rbp + " + offset + "], rax");
                        } else {
                            writer.println("  lea rcx, [rbp + " + offset + "]");
                            writer.println("  call " + funcionRead);
                            regAllocator.invalidateCallerSavedRegisters();
                        }
                        regAllocator.invalidateVariable(i.operando1);
                        if (i.operando1.matches("t\\d+")) {
                            tempTypes.put(i.operando1, tipoTempRead);
                        }
                    }
                } else {
                    writer.println("  ; ERROR: Destino desconocido para READ: " + i.operando1);
                }
                break;
            case "CONCAT":
                if (i.operando1 == null || i.operando2 == null) {
                    writer.println("  ; ERROR: Operando nulo para CONCAT");
                    break;
                }

                writer.println("  ; CONCAT: Invalidando r14 y r15 para uso manual");

                String var_en_r14 = regAllocator.registroOcupadoPor.get("r14");
                String var_en_r15 = regAllocator.registroOcupadoPor.get("r15");

                if (var_en_r14 != null) {
                    regAllocator.invalidateVariable(var_en_r14);
                }
                if (var_en_r15 != null) {
                    regAllocator.invalidateVariable(var_en_r15);
                }

                regAllocator.registrosLibres.remove("r14");
                regAllocator.registrosLibres.remove("r15");

                String regStr2_concat = getOperandAsString(i.operando2);
                writer.println("  mov r15, " + regStr2_concat);

                String regStr1_concat = getOperandAsString(i.operando1);
                writer.println("  mov r14, " + regStr1_concat);

                writer.println("  ; CONCAT (malloc + sprintf)");

                Set<String> excluirVolatiles = new HashSet<>();
                excluirVolatiles.add("r10");
                excluirVolatiles.add("r11");

                String regLen1 = regAllocator.encontrarRegistroLibre(excluirVolatiles);

                excluirVolatiles.add(regLen1);

                String regLen2 = regAllocator.encontrarRegistroLibre(excluirVolatiles);

                String regTotalLen = regLen1;

                writer.println("  mov rcx, r14");
                writer.println("  call strlen");
                regAllocator.invalidateCallerSavedRegisters();

                writer.println("  mov " + regLen1 + ", rax");

                writer.println("  mov rcx, r15");
                writer.println("  call strlen");
                regAllocator.invalidateCallerSavedRegisters();

                writer.println("  mov " + regLen2 + ", rax");

                writer.println("  add " + regTotalLen + ", " + regLen2);

                writer.println("  inc " + regTotalLen);
                writer.println("  mov rcx, " + regTotalLen);
                writer.println("  call malloc");
                regAllocator.invalidateCallerSavedRegisters();

                excluirVolatiles.add("rax");
                excluirVolatiles.add("r14");
                excluirVolatiles.add("r15");

                String regTempPtr = regAllocator.encontrarRegistroLibre(excluirVolatiles);

                writer.println("  mov " + regTempPtr + ", rax ; Guardar new_ptr en registro seguro");

                String regDestReal = regDest;

                writer.println("  mov rcx, " + regTempPtr + " ; Arg 1 = new_ptr (desde " + regTempPtr + ")");
                writer.println("  lea rdx, [rel fmt_str_str]");
                writer.println("  mov r8, r14");
                writer.println("  mov r9, r15");
                writer.println("  mov rax, 0            ;  0 args float");
                writer.println("  call sprintf");
                regAllocator.invalidateCallerSavedRegisters();

                writer.println("  mov " + regDestReal + ", " + regTempPtr + " ; MOVER new_ptr de " + regTempPtr + " a "
                        + regDestReal + "");

                writer.println("  ; Devolviendo registros temporales de CONCAT");

                if (regLen1 != null && !regLen1.equals(regDestReal)) {
                    regAllocator.freeTempRegister(regLen1);
                }
                if (regLen2 != null && !regLen2.equals(regDestReal)) {
                    regAllocator.freeTempRegister(regLen2);
                }
                if (!"r14".equals(regDestReal)) {
                    regAllocator.freeTempRegister("r14");
                }
                if (!"r15".equals(regDestReal)) {
                    regAllocator.freeTempRegister("r15");
                }
                if (regTempPtr != null && !regTempPtr.equals(regDestReal)) {
                    regAllocator.freeTempRegister(regTempPtr);
                }

                int tipo1_concat = getOperandType(i.operando1);
                int tipo2_concat = getOperandType(i.operando2);

                if (tipo1_concat != JCSharp.TOK_DATO_CADENA && regStr1_concat != null && !regStr1_concat.equals("rax")
                        && !regStr1_concat.equals(regDestReal)
                        && java.util.Arrays.asList(REGISTROS_DISPONIBLES).contains(regStr1_concat)) {
                    regAllocator.freeTempRegister(regStr1_concat);
                } else if (tipo1_concat == JCSharp.TOK_DATO_CADENA && esVariable(i.operando1)) {
                    regAllocator.invalidateVariable(i.operando1);
                }

                if (tipo2_concat != JCSharp.TOK_DATO_CADENA && regStr2_concat != null && !regStr2_concat.equals("rax")
                        && !regStr2_concat.equals(regDestReal)
                        && java.util.Arrays.asList(REGISTROS_DISPONIBLES).contains(regStr2_concat)) {
                    regAllocator.freeTempRegister(regStr2_concat);
                } else if (tipo2_concat == JCSharp.TOK_DATO_CADENA && esVariable(i.operando2)) {
                    regAllocator.invalidateVariable(i.operando2);
                }

                tempTypes.put(tempVarName, "string");
                break;
            case "if_false":
            case "if_true":
                if (i.operando1 == null || i.operando2 == null) {
                    writer.println("  ; ERROR: Operando nulo para " + i.operador);
                    break;
                }

                reg1 = getOperandRegister(i.operando1, null);

                writer.println("  cmp " + reg1 + ", 0");
                String jmpCmd = i.operador.equals("if_false") ? "je" : "jne";
                writer.println("  " + jmpCmd + " ." + i.operando2);
                break;

            case "==":
            case "!=":
            case "<":
            case "<=":
            case ">":
            case ">=":
                if (i.operando1 == null || i.operando2 == null) {
                    writer.println("  ; ERROR: Operando nulo para comparación");
                    break;
                }

                int tipoC1 = getOperandType(i.operando1);
                int tipoC2 = getOperandType(i.operando2);
                boolean esFloatC = (tipoC1 == JCSharp.TOK_DATO_FLOTANTE || tipoC2 == JCSharp.TOK_DATO_FLOTANTE);

                boolean esStringC = (tipoC1 == JCSharp.TOK_DATO_CADENA || tipoC2 == JCSharp.TOK_DATO_CADENA);

                if (defineTemp) {
                    tempTypes.put(tempVarName, "bool");
                }

                if (regDest == null) {
                    regDest = regAllocator.getRegisterDestino(tempVarName);
                }

                if (esStringC) {
                    if (!i.operador.equals("==") && !i.operador.equals("!=")) {
                        writer.println("  ; ADVERTENCIA: Comparación '" + i.operador
                                + "' no soportada para strings. Tratando como '!='.");
                    }

                    Set<String> excluirOp1_str = new HashSet<>();
                    if (regDest != null)
                        excluirOp1_str.add(regDest);
                    reg1 = getOperandRegister(i.operando1, excluirOp1_str);

                    Set<String> excluirOp2_str = new HashSet<>(excluirOp1_str);
                    excluirOp2_str.add(reg1);
                    reg2 = getOperandRegister(i.operando2, excluirOp2_str);

                    writer.println("  mov rcx, " + reg1);
                    writer.println("  mov rdx, " + reg2);
                    writer.println("  call strcmp");
                    regAllocator.invalidateCallerSavedRegisters();

                    writer.println("  cmp rax, 0");
                    String setCmd = i.operador.equals("==") ? "sete" : "setne";

                    writer.println("  " + setCmd + " al");
                    writer.println("  movzx " + regDest + ", al");

                } else if (esFloatC) {

                    Set<String> excluirOp1_float = new HashSet<>();
                    if (regDest != null)
                        excluirOp1_float.add(regDest);
                    reg1 = getOperandRegister(i.operando1, excluirOp1_float);

                    Set<String> excluirOp2_float = new HashSet<>(excluirOp1_float);
                    excluirOp2_float.add(reg1);
                    reg2 = getOperandRegister(i.operando2, excluirOp2_float);

                    if (tipoC1 == JCSharp.TOK_DATO_FLOTANTE) {
                        writer.println("  movq xmm0, " + reg1 + " ; Op1: Cargar float");
                    } else {
                        writer.println("  cvtsi2sd xmm0, " + reg1 + " ; Op1: Convertir int a float");
                    }

                    if (tipoC2 == JCSharp.TOK_DATO_FLOTANTE) {
                        writer.println("  movq xmm1, " + reg2 + " ; Op2: Cargar float");
                    } else {
                        writer.println("  cvtsi2sd xmm1, " + reg2 + " ; Op2: Convertir int a float");
                    }

                    writer.println(
                            "  ucomisd xmm0, xmm1 ; Comparación Escalar No Ordenada (Doble) (Unordered Compare Scalar Double)");

                    String setCmd = "";
                    switch (i.operador) {
                        case "==":
                            setCmd = "sete";
                            break;
                        case "!=":
                            setCmd = "setne";
                            break;
                        case "<":
                            setCmd = "setb";
                            break;
                        case "<=":
                            setCmd = "setbe";
                            break;
                        case ">":
                            setCmd = "seta";
                            break;
                        case ">=":
                            setCmd = "setae";
                            break;
                    }
                    writer.println("  " + setCmd + " al");
                    writer.println("  movzx " + regDest + ", al");

                } else {

                    Set<String> excluirOp1_int = new HashSet<>();
                    if (regDest != null)
                        excluirOp1_int.add(regDest);
                    reg1 = getOperandRegister(i.operando1, excluirOp1_int);

                    Set<String> excluirOp2_int = new HashSet<>(excluirOp1_int);
                    excluirOp2_int.add(reg1);
                    reg2 = getOperandRegister(i.operando2, excluirOp2_int);

                    writer.println("  cmp " + reg1 + ", " + reg2);
                    String setCmd = "";
                    switch (i.operador) {
                        case "==":
                            setCmd = "sete";
                            break;
                        case "!=":
                            setCmd = "setne";
                            break;
                        case "<":
                            setCmd = "setl";
                            break;
                        case "<=":
                            setCmd = "setle";
                            break;
                        case ">":
                            setCmd = "setg";
                            break;
                        case ">=":
                            setCmd = "setge";
                            break;
                    }
                    writer.println("  " + setCmd + " al");
                    writer.println("  movzx " + regDest + ", al");
                }

                if (esVariable(i.operando1) && reg1 != null && reg1.equals(regDest)) {
                    regAllocator.invalidateVariable(i.operando1);
                }
                if (esVariable(i.operando2) && reg2 != null && reg2.equals(regDest)) {
                    regAllocator.invalidateVariable(i.operando2);
                }
                break;
            case "goto":
                if (i.operando1 == null) {
                    writer.println("  ; ERROR: Operando 1 nulo para goto");
                    break;
                }
                writer.println("  jmp ." + i.operando1);
                break;

            case "param":
                if (i.operando1 == null) {
                    writer.println("  ; ERROR: Operando 1 nulo para param");
                    break;
                }
                paramsParaCall.add(i.operando1);
                break;

            case "param_load":
                writer.println("  ; INFO: param_load " + i.operando1 + " manejado antes.");
                break;

            case "CALL":
                if (i.operando1 == null || i.operando2 == null) {
                    writer.println("  ; ERROR: Operando nulo para CALL");
                    break;
                }

                int numArgs = paramsParaCall.size();
                int stackArgs = 0;

                if (numArgs > 4) {
                    writer.println("  ; Preparando argumentos en pila");
                    for (int k = numArgs - 1; k >= 4; k--) {
                        reg1 = getOperandRegister(paramsParaCall.get(k), null);
                        writer.println("  push " + reg1);
                        stackArgs++;
                    }
                }
                for (int k = Math.min(numArgs, 4) - 1; k >= 0; k--) {
                    reg1 = getOperandRegister(paramsParaCall.get(k), null);
                    writer.println("  mov " + REGISTROS_ARGS[k] + ", " + reg1);
                }

                writer.println("  call " + i.operando1);

                regAllocator.invalidateCallerSavedRegisters();

                List<String> varsToInvalidate = new ArrayList<>();
                for (Map.Entry<String, String> entry : regAllocator.varEnRegistro.entrySet()) {
                    if (globalVariables.contains(entry.getKey())) {
                        varsToInvalidate.add(entry.getKey());
                    }
                }
                for (String var : varsToInvalidate) {
                    regAllocator.invalidateVariable(var);
                }

                if (stackArgs > 0) {
                    writer.println("  add rsp, " + (stackArgs * 8));
                }
                paramsParaCall.clear();

                if (offsetsVariables.containsKey(tempVarName)) {
                    regDest = regAllocator.getRegisterDestino(tempVarName);
                    writer.println("  mov " + regDest + ", rax");
                    regAllocator.writeBackVariable(tempVarName, regDest);

                    JCSharp.FuncionSimbolo func = tablaFunciones.get(i.operando1);
                    int tipoRetorno = (func != null) ? func.tipoRetorno : JCSharp.TOK_DATO_ENTERO;
                    tempTypes.put(tempVarName, tipoEnteroAString(tipoRetorno));
                }
                break;

            case "return":
                if (i.operando1 != null) {

                    reg1 = getOperandRegister(i.operando1, null);

                    if (!reg1.equals("rax")) {
                        writer.println("  mov rax, " + reg1);
                    }
                } else {
                    writer.println("  xor rax, rax");
                }
                writer.println("  jmp .L_" + this.funcActualNombre + "_end");
                break;

            case "PRINTLN":
                if (i.operando1 == null) {
                    writer.println("  ; ERROR: Operando 1 nulo para PRINTLN");
                    break;
                }

                int tipoPrintln = getOperandType(i.operando1);
                String regPrintln = getOperandRegister(i.operando1, null);

                writer.println("  mov rcx, " + regPrintln);
                String helperDePrintln = "_print_int";
                switch (tipoPrintln) {
                    case JCSharp.TOK_DATO_CADENA:
                        helperDePrintln = "_print";
                        break;
                    case JCSharp.TOK_DATO_ENTERO:
                        helperDePrintln = "_print_int";
                        break;
                    case JCSharp.TOK_DATO_CARACTER:
                        helperDePrintln = "_print_char";
                        break;
                    case JCSharp.TOK_DATO_BOOLEANO:
                        helperDePrintln = "_print_bool";
                        break;
                    case JCSharp.TOK_DATO_FLOTANTE:
                        helperDePrintln = "_print_float";
                        break;
                    default:
                        writer.println(
                                "  ; ADVERTENCIA: Tipo desconocido para PRINTLN (" + tipoPrintln
                                        + "), usando _print_int.");
                        helperDePrintln = "_print_int";
                }
                writer.println("  call " + helperDePrintln);
                regAllocator.invalidateCallerSavedRegisters();

                writer.println("  call _print_nl");
                regAllocator.invalidateCallerSavedRegisters();

                break;

            case "PRINT":
                if (i.operando1 == null) {
                    writer.println("  ; ERROR: Operando 1 nulo para PRINT");
                    break;
                }

                int tipoPrint = getOperandType(i.operando1);

                String regPrint = getOperandRegister(i.operando1, null);

                writer.println("  mov rcx, " + regPrint);
                String helperDePrint = "_print_int";
                switch (tipoPrint) {
                    case JCSharp.TOK_DATO_CADENA:
                        helperDePrint = "_print";
                        break;
                    case JCSharp.TOK_DATO_ENTERO:
                        helperDePrint = "_print_int";
                        break;
                    case JCSharp.TOK_DATO_CARACTER:
                        helperDePrint = "_print_char";
                        break;
                    case JCSharp.TOK_DATO_BOOLEANO:
                        helperDePrint = "_print_bool";
                        break;
                    case JCSharp.TOK_DATO_FLOTANTE:
                        helperDePrint = "_print_float";
                        break;
                    default:
                        writer.println(
                                "  ; ADVERTENCIA: Tipo desconocido para PRINT (" + tipoPrint + "), usando _print_int.");
                        helperDePrint = "_print_int";
                }
                writer.println("  call " + helperDePrint);
                regAllocator.invalidateCallerSavedRegisters();

                break;
            case "malloc":
                if (i.operando1 == null || i.operando2 == null) {
                    writer.println("  ; ERROR: Operando nulo para malloc");
                    break;
                }

                if (esArreglo(i.operando1) && esNumero(i.operando2)) {
                    JCSharp.ArregloSimbolo arrSim = tablaArreglos.get(i.operando1);

                    int tipoDato = (arrSim != null) ? arrSim.tipoDato : JCSharp.TOK_DATO_ENTERO;

                    int tamanoElementoReal = getElementSize(tipoDato);
                    int tamanoElementoCIO = getElementSize_CIO(tipoDato);

                    writer.println("  ; INFO: Corrigiendo malloc para arreglo '" + i.operando1 + "' (tipo: "
                            + tipoEnteroAString(tipoDato) + ")");

                    if (tamanoElementoCIO <= 0 || tamanoElementoReal % tamanoElementoCIO != 0) {
                        writer.println("  ; ADVERTENCIA: Tamaños CIO/Real no compatibles (" + tamanoElementoCIO + "->"
                                + tamanoElementoReal + "). Usando tamaño original.");

                        reg2 = getOperandRegister(i.operando2, null);

                    } else {
                        try {
                            int tamanoTotalCIO = Integer.parseInt(i.operando2);
                            int numElementos = tamanoTotalCIO / tamanoElementoCIO;
                            int tamanoTotalReal = numElementos * tamanoElementoReal;

                            writer.println("  ; -> Tamaño CIO: " + tamanoTotalCIO + " (elementos: " + numElementos
                                    + " * " + tamanoElementoCIO + " bytes/elem_cio)");
                            writer.println("  ; -> Tamaño Real: " + tamanoTotalReal + " (elementos: " + numElementos
                                    + " * " + tamanoElementoReal + " bytes/elem_real)");

                            reg2 = getOperandRegister(String.valueOf(tamanoTotalReal), null);

                        } catch (NumberFormatException e) {
                            writer.println("  ; ERROR: No se pudo parsear tamaño de malloc '" + i.operando2
                                    + "'. Usando valor original.");

                            reg2 = getOperandRegister(i.operando2, null);

                        }
                    }

                } else {

                    reg2 = getOperandRegister(i.operando2, null);

                }
                if (globalVariables.contains(i.operando1)) {

                    writer.println("  mov rcx, " + reg2);
                    writer.println("  call malloc");
                    regAllocator.invalidateCallerSavedRegisters();

                    writer.println("  mov [rel " + i.operando1 + "], rax");

                    regDest = regAllocator.getRegisterDestino(i.operando1);
                    if (!regDest.equals("rax")) {
                        writer.println("  mov " + regDest + ", rax");
                    }

                } else {

                    regDest = regAllocator.getRegisterDestino(i.operando1);
                    writer.println("  mov rcx, " + reg2);
                    writer.println("  call malloc");
                    regAllocator.invalidateCallerSavedRegisters();
                    writer.println("  mov " + regDest + ", rax");
                    regAllocator.writeBackVariable(i.operando1, regDest);
                }

                if (i.operando1.matches("t\\d+")) {
                    tempTypes.put(i.operando1, "pointer");
                }
                break;
            default:
                writer.println("  ; ADVERTENCIA: Operador CI no implementado: " + i.operador);
        }

        if (defineTemp && regDest != null) {
            regAllocator.writeBackVariable(tempVarName, regDest);
        }
    }

    private int getElementSize(int tipoDato) {
        switch (tipoDato) {
            case JCSharp.TOK_DATO_FLOTANTE:
                return 8;
            case JCSharp.TOK_DATO_CADENA:
                return 8;
            case JCSharp.TOK_DATO_ENTERO:
                return 4;
            case JCSharp.TOK_DATO_CARACTER:
                return 1;
            case JCSharp.TOK_DATO_BOOLEANO:
                return 1;
            default:
                return 8;
        }
    }

    private int getElementSize_CIO(int tipoDato) {

        switch (tipoDato) {
            case JCSharp.TOK_DATO_FLOTANTE:
                return 8;
            case JCSharp.TOK_DATO_CADENA:
                return 8;
            case JCSharp.TOK_DATO_ENTERO:
                return 4;
            case JCSharp.TOK_DATO_CARACTER:
                return 1;
            case JCSharp.TOK_DATO_BOOLEANO:
                return 1;
            default:
                return 8;
        }

    }

    private int getOperandType(String operando) {
        if (operando == null) {
            return JCSharp.TOK_DATO_ENTERO;
        }

        if (esStringLiteral(operando)) {
            return JCSharp.TOK_DATO_CADENA;
        }
        if (esCharLiteral(operando)) {
            return JCSharp.TOK_DATO_CARACTER;
        }
        if (esBoolLiteral(operando)) {
            return JCSharp.TOK_DATO_BOOLEANO;
        }
        if (esNumero(operando)) {
            return JCSharp.TOK_DATO_ENTERO;
        }
        if (esFloatLiteral(operando)) {
            return JCSharp.TOK_DATO_FLOTANTE;
        }

        if (operando.startsWith("*")) {
            String operandoDireccion = operando.substring(operando.indexOf("(") + 1, operando.lastIndexOf(")")).trim();
            String addrVar;
            if (operandoDireccion.matches("\\d+")) {
                addrVar = "t" + operandoDireccion;
            } else {
                addrVar = operandoDireccion;
            }

            String typeStr = tempTypes.get(addrVar);
            String baseType = "int";

            if (typeStr == null && esArreglo(addrVar)) {
                JCSharp.ArregloSimbolo arrSim = tablaArreglos.get(addrVar);
                if (arrSim != null) {
                    baseType = tipoEnteroAString(arrSim.tipoDato);
                }
            } else if (typeStr != null && typeStr.startsWith("pointer_")) {
                baseType = typeStr.substring(8);
            }

            switch (baseType) {
                case "float":
                    return JCSharp.TOK_DATO_FLOTANTE;
                case "string":
                    return JCSharp.TOK_DATO_CADENA;
                case "char":
                    return JCSharp.TOK_DATO_CARACTER;
                case "bool":
                    return JCSharp.TOK_DATO_BOOLEANO;
                case "int":
                default:
                    return JCSharp.TOK_DATO_ENTERO;
            }
        }

        if (operando.startsWith("(")) {
            String tempVarName = "t" + operando.replaceAll("[() ]", "");
            String typeStr = tempTypes.get(tempVarName);

            if ("string".equals(typeStr)) {
                return JCSharp.TOK_DATO_CADENA;
            }

            if ("float".equals(typeStr)) {
                return JCSharp.TOK_DATO_FLOTANTE;
            }
            if ("char".equals(typeStr)) {
                return JCSharp.TOK_DATO_CARACTER;
            }
            if ("bool".equals(typeStr)) {
                return JCSharp.TOK_DATO_BOOLEANO;
            }

            return JCSharp.TOK_DATO_ENTERO;
        }

        if (esVariable(operando)) {
            JCSharp.Simbolo simbolo = tablaSimbolos.get(operando);
            if (simbolo != null) {
                return simbolo.tipoDato;
            } else {

                String typeStr = tempTypes.get(operando);
                if ("string".equals(typeStr)) {
                    return JCSharp.TOK_DATO_CADENA;
                }

                if ("float".equals(typeStr)) {
                    return JCSharp.TOK_DATO_FLOTANTE;
                }
                if ("char".equals(typeStr)) {
                    return JCSharp.TOK_DATO_CARACTER;
                }
                if ("bool".equals(typeStr)) {
                    return JCSharp.TOK_DATO_BOOLEANO;
                }

                return JCSharp.TOK_DATO_ENTERO;
            }
        }

        return JCSharp.TOK_DATO_ENTERO;
    }

    private String tipoEnteroAString(int tipo) {
        switch (tipo) {
            case JCSharp.TOK_DATO_CADENA:
                return "string";
            case JCSharp.TOK_DATO_FLOTANTE:
                return "float";
            case JCSharp.TOK_DATO_ENTERO:
                return "int";
            case JCSharp.TOK_DATO_BOOLEANO:
                return "bool";
            case JCSharp.TOK_DATO_CARACTER:
                return "char";
            default:
                return "int";
        }
    }

    private boolean esOperadorQueDefineOp1(String operador) {
        return "=".equals(operador) || "READ".equals(operador) || "malloc".equals(operador);
    }

    private boolean esLiteral(String s) {
        return s != null && (s.matches("-?\\d+")
                || s.startsWith("\"")
                || s.equals("true") || s.equals("false")
                || esCharLiteral(s)
                || esFloatLiteral(s));
    }

    private boolean esFloatLiteral(String s) {
        return s != null && s.matches("-?\\d+\\.\\d+");
    }

    private boolean esNumero(String s) {
        return s != null && s.matches("-?\\d+");
    }

    private boolean esCharLiteral(String s) {

        return s != null && s.length() == 3 && s.charAt(0) == '\'' && s.charAt(2) == '\'';
    }

    private boolean esBoolLiteral(String s) {
        return s != null && (s.equals("true") || s.equals("false"));
    }

    private boolean esInstruccionCritica(Instruccion i) {
        if (i == null || i.operador == null) {
            return true;
        }
        return i.operador.equals("PRINT")
                || i.operador.equals("READ")
                || i.operador.equals("return")
                || i.operador.contains("if")
                || i.operador.equals("goto")
                || i.operador.equals("param")
                || i.operador.equals("param_load")
                || i.operador.equals("CALL")
                || i.operador.equals("malloc")
                || ("=".equals(i.operador) && esReferencia(i.operando1))
                || "CHECK_BOUNDS".equals(i.operador);
    }

    private String normalizarLiteral(String s) {
        if (s == null) {
            return "0";
        }
        if (s.equals("true")) {
            return "1";
        }
        if (s.equals("false")) {
            return "0";
        }
        if (s.startsWith("\"")) {

            String label = stringLiterals.get(s);
            if (label == null) {
                writer.println("  ; ERROR INTERNO: Literal string '" + s + "' no encontrado en stringLiterals.");
                return "\"error_literal_not_found\"";
            }
            return label;
        }
        if (esCharLiteral(s)) {
            return "" + (int) s.charAt(1);

        }
        if (esFloatLiteral(s)) {
            try {

                long bits = Double.doubleToRawLongBits(Double.parseDouble(s));
                return bits + " ; (float " + s + ")";
            } catch (NumberFormatException e) {
                return "0";
            }
        }
        return s;
    }

    private boolean esStringLiteral(String s) {
        return s != null && s.startsWith("\"") && s.endsWith("\"");
    }

    private boolean esVariable(String s) {
        return s != null && (s.startsWith("$") || s.startsWith("@") || s.startsWith("#") || s.matches("t\\d+"));
    }

    private boolean isPointerTemporal(String operando) {
        if (operando == null)
            return false;
        if (esArreglo(operando))
            return true;

        String tempVarName = null;
        if (operando.startsWith("(")) {
            tempVarName = "t" + operando.replaceAll("[() ]", "");
        } else if (operando.matches("t\\d+")) {
            tempVarName = operando;
        }

        if (tempVarName != null) {
            String typeStr = tempTypes.get(tempVarName);
            return typeStr != null && typeStr.startsWith("pointer_");
        }
        return false;
    }

    private boolean esArreglo(String s) {
        if (s == null) {
            return false;
        }
        if (s.startsWith("@")) {
            return true;
        }

        JCSharp.Simbolo simbolo = tablaSimbolos.get(s);
        if (simbolo != null) {

            return simbolo.nombre.startsWith("@") || tablaArreglos.containsKey(simbolo.nombre);
        }

        return tablaArreglos != null && tablaArreglos.containsKey(s);
    }

    private boolean esReferencia(String s) {

        return s != null && s.matches("\\*?\\( *[@$]?[a-zA-Z0-9_]+ *\\)");

    }

    private String get8BitRegisterName(String reg64) {
        if (reg64 == null) {
            return "al";
        }
        switch (reg64) {
            case "rax":
                return "al";
            case "rbx":
                return "bl";
            case "rcx":
                return "cl";
            case "rdx":
                return "dl";
            case "rsi":
                return "sil";
            case "rdi":
                return "dil";
            case "rbp":
                return "bpl";
            case "rsp":
                return "spl";
            case "r8":
                return "r8b";
            case "r9":
                return "r9b";
            case "r10":
                return "r10b";
            case "r11":
                return "r11b";
            case "r12":
                return "r12b";
            case "r13":
                return "r13b";
            case "r14":
                return "r14b";
            case "r15":
                return "r15b";
            default:
                return "al";
        }
    }

    private String get32BitRegisterName(String reg64) {
        if (reg64 == null) {
            return "eax";

        }
        switch (reg64) {
            case "rax":
                return "eax";
            case "rbx":
                return "ebx";
            case "rcx":
                return "ecx";
            case "rdx":
                return "edx";
            case "rsi":
                return "esi";
            case "rdi":
                return "edi";
            case "rbp":
                return "ebp";
            case "rsp":
                return "esp";
            case "r8":
                return "r8d";
            case "r9":
                return "r9d";
            case "r10":
                return "r10d";
            case "r11":
                return "r11d";
            case "r12":
                return "r12d";
            case "r13":
                return "r13d";
            case "r14":
                return "r14d";
            case "r15":
                return "r15d";
            default:
                return "eax";
        }
    }

    private void analizarDependencias() {

        helpersRequeridos.add("CHCP");
        helpersRequeridos.add("PAUSA");
        helpersRequeridos.add("PRINT_NL");

        List<Instruccion> todasLasInstrucciones = new ArrayList<>(instruccionesGlobales);
        for (List<Instruccion> funcInstrucciones : mapaFunciones.values()) {
            todasLasInstrucciones.addAll(funcInstrucciones);
        }

        for (Instruccion i : todasLasInstrucciones) {
            if (i == null || i.operador == null)
                continue;

            analizarInstruccionParaDependencias(i);
        }

        resolverDependenciasAnidadas();

    }

    private void analizarInstruccionParaDependencias(Instruccion i) {

        String tempVarName = "t" + i.indiceOriginal;

        switch (i.operador) {

            case "=":
                if (i.operando1 != null && i.operando2 != null) {
                    int tipoFuenteInt = getOperandType(i.operando2);
                    String tipoDestStr = tipoEnteroAString(tipoFuenteInt);
                    if (tipoFuenteInt == -999) {
                        String tipoFuenteTemporal = tempTypes.get(i.operando2.replaceAll("[() ]", "t"));
                        if (tipoFuenteTemporal != null) {
                            tipoDestStr = tipoFuenteTemporal;
                        }
                    }
                    if (tipoDestStr != null) {
                        tempTypes.put(i.operando1, tipoDestStr);
                    }
                }
                break;

            case "+":
            case "-":
            case "*":
            case "/":
            case "%":
                if (i.operando1 != null && i.operando2 != null && i.indiceOriginal != -1) {
                    int tipo1 = getOperandType(i.operando1);
                    int tipo2 = getOperandType(i.operando2);
                    boolean isPtr1 = esArreglo(i.operando1) || isPointerTemporal(i.operando1);
                    boolean isPtr2 = esArreglo(i.operando2) || isPointerTemporal(i.operando2);
                    boolean isInt1 = (tipo1 == JCSharp.TOK_DATO_ENTERO);
                    boolean isInt2 = (tipo2 == JCSharp.TOK_DATO_ENTERO);
                    boolean esAritmeticaPuntero = (isPtr1 && isInt2) || (isInt1 && isPtr2);
                    boolean esFloat = !esAritmeticaPuntero
                            && (tipo1 == JCSharp.TOK_DATO_FLOTANTE || tipo2 == JCSharp.TOK_DATO_FLOTANTE);

                    String tipoResultado;
                    if (esAritmeticaPuntero) {
                        String punteroOp = isPtr1 ? i.operando1 : i.operando2;
                        String tipoBase = "int";
                        if (esArreglo(punteroOp)) {
                            JCSharp.ArregloSimbolo arrSim = tablaArreglos.get(punteroOp);
                            if (arrSim != null)
                                tipoBase = tipoEnteroAString(arrSim.tipoDato);
                        } else {
                            String tempTipo = tempTypes.get(punteroOp.replaceAll("[() ]", "t"));
                            if (tempTipo != null && tempTipo.startsWith("pointer_"))
                                tipoBase = tempTipo.substring(8);
                        }
                        tipoResultado = "pointer_" + tipoBase;
                    } else if (esFloat) {
                        tipoResultado = "float";
                    } else {
                        tipoResultado = "int";
                    }
                    tempTypes.put(tempVarName, tipoResultado);
                }

                if (i.operador.equals("/") || i.operador.equals("%")) {
                    helpersRequeridos.add("ERROR_DIV_CERO");
                }
                break;

            case "neg":
                tempTypes.put(tempVarName, "int");
                break;
            case "&&":
            case "||":
                tempTypes.put(tempVarName, "bool");
                break;
            case "NOT":
                tempTypes.put(tempVarName, "bool");
                break;
            case "==":
            case "!=":
            case "<":
            case "<=":
            case ">":
            case ">=":
                tempTypes.put(tempVarName, "bool");
                break;

            case "CONCAT":
                tempTypes.put(tempVarName, "string");

                helpersRequeridos.add("CONCAT");
                int tipo1_concat = getOperandType(i.operando1);
                int tipo2_concat = getOperandType(i.operando2);
                if (tipo1_concat != JCSharp.TOK_DATO_CADENA) {
                    if (tipo1_concat == JCSharp.TOK_DATO_FLOTANTE)
                        helpersRequeridos.add("FLOAT_TO_STR");
                    else if (tipo1_concat == JCSharp.TOK_DATO_BOOLEANO)
                        helpersRequeridos.add("BOOL_TO_STR");
                    else if (tipo1_concat == JCSharp.TOK_DATO_CARACTER)
                        helpersRequeridos.add("CHAR_TO_STR");
                    else
                        helpersRequeridos.add("INT_TO_STR");
                }
                if (tipo2_concat != JCSharp.TOK_DATO_CADENA) {
                    if (tipo2_concat == JCSharp.TOK_DATO_FLOTANTE)
                        helpersRequeridos.add("FLOAT_TO_STR");
                    else if (tipo2_concat == JCSharp.TOK_DATO_BOOLEANO)
                        helpersRequeridos.add("BOOL_TO_STR");
                    else if (tipo2_concat == JCSharp.TOK_DATO_CARACTER)
                        helpersRequeridos.add("CHAR_TO_STR");
                    else
                        helpersRequeridos.add("INT_TO_STR");
                }
                break;

            case "CALL":
                if (i.operando1 != null) {
                    JCSharp.FuncionSimbolo func = tablaFunciones.get(i.operando1.replace("_", ""));
                    int tipoRetorno = (func != null) ? func.tipoRetorno : JCSharp.TOK_DATO_ENTERO;
                    tempTypes.put(tempVarName, tipoEnteroAString(tipoRetorno));
                }
                break;

            case "malloc":
                if (i.operando1 != null) {

                    JCSharp.ArregloSimbolo arrSim = tablaArreglos.get(i.operando1);
                    String tipoBase = "int";
                    if (arrSim != null) {
                        tipoBase = tipoEnteroAString(arrSim.tipoDato);
                    }
                    tempTypes.put(i.operando1, "pointer_" + tipoBase);
                }
                break;

            case "PRINTLN":
                helpersRequeridos.add("PRINT_NL");

            case "PRINT":
                int tipoPrint = getOperandType(i.operando1);
                switch (tipoPrint) {
                    case JCSharp.TOK_DATO_CADENA:
                        helpersRequeridos.add("PRINT_STRING");
                        break;
                    case JCSharp.TOK_DATO_FLOTANTE:
                        helpersRequeridos.add("PRINT_FLOAT");
                        break;
                    case JCSharp.TOK_DATO_CARACTER:
                        helpersRequeridos.add("PRINT_CHAR");
                        break;
                    case JCSharp.TOK_DATO_BOOLEANO:
                        helpersRequeridos.add("PRINT_BOOL");
                        break;
                    case JCSharp.TOK_DATO_ENTERO:
                    default:
                        helpersRequeridos.add("PRINT_INT");
                        break;
                }

                break;
            case "READ":
                String tipoTempRead = "int";
                int tipoRead = getOperandType(i.operando1);
                switch (tipoRead) {
                    case JCSharp.TOK_DATO_CADENA:
                        helpersRequeridos.add("READ_STRING");
                        tipoTempRead = "string";
                        break;
                    case JCSharp.TOK_DATO_FLOTANTE:
                        helpersRequeridos.add("READ_FLOAT");
                        tipoTempRead = "float";
                        break;
                    case JCSharp.TOK_DATO_CARACTER:
                        helpersRequeridos.add("READ_CHAR");
                        tipoTempRead = "char";
                        break;
                    case JCSharp.TOK_DATO_BOOLEANO:
                        helpersRequeridos.add("READ_BOOL");
                        tipoTempRead = "bool";
                        break;
                    case JCSharp.TOK_DATO_ENTERO:
                    default:
                        helpersRequeridos.add("READ_INT");
                        tipoTempRead = "int";
                        break;
                }

                if (i.operando1.matches("t\\d+")) {
                    tempTypes.put(i.operando1, tipoTempRead);
                }
                break;

            case "CHECK_BOUNDS":
                helpersRequeridos.add("ERROR_INDICE_FUERA_RANGO");
                break;
        }
    }

    private void resolverDependenciasAnidadas() {
        boolean huboCambios = true;
        while (huboCambios) {
            huboCambios = false;

            Set<String> helpersNuevos = new HashSet<>();

            for (String helper : new ArrayList<>(helpersRequeridos)) {
                switch (helper) {
                    case "PRINT_BOOL":

                        if (!helpersRequeridos.contains("PRINT_STRING")) {
                            helpersNuevos.add("PRINT_STRING");
                        }
                        break;
                    case "READ_INT":
                    case "READ_CHAR":
                    case "READ_BOOL":
                    case "READ_FLOAT":
                        if (!helpersRequeridos.contains("CLEAR_STDIN")) {
                            helpersNuevos.add("CLEAR_STDIN");
                        }
                        break;
                    case "ERROR_DIV_CERO":
                    case "ERROR_INDICE_FUERA_RANGO":
                        if (!helpersRequeridos.contains("ERROR_FATAL")) {
                            helpersNuevos.add("ERROR_FATAL");
                        }
                        break;
                    case "ERROR_FATAL":
                        if (!helpersRequeridos.contains("PRINT_STRING")) {
                            helpersNuevos.add("PRINT_STRING");
                        }
                        if (!helpersRequeridos.contains("PRINT_NL")) {
                            helpersNuevos.add("PRINT_NL");
                        }
                        break;

                }
            }

            if (!helpersNuevos.isEmpty()) {
                helpersRequeridos.addAll(helpersNuevos);
                huboCambios = true;
            }

        }
    }
}