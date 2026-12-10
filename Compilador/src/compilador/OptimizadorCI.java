import java.io.BufferedReader;
import java.io.FileReader;
import java.io.PrintWriter;
import java.util.*;
import java.util.function.Consumer;
import java.util.function.Function;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.stream.Collectors;

public class OptimizadorCI {

    private static class Instruccion {
        int indiceOriginal = -1;
        String operador, operando1, operando2;
        boolean eliminada = false;
        boolean esEtiqueta = false;
        String etiquetaNombre = null;
        BasicBlock bloquePadre = null;
        int loopDepth = 0;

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
            this.indiceOriginal = -1;
        }

        public Instruccion cloneInstruccion() {
            Instruccion clon = new Instruccion(this.indiceOriginal, this.operador, this.operando1, this.operando2);
            clon.esEtiqueta = this.esEtiqueta;
            clon.etiquetaNombre = this.etiquetaNombre;
            return clon;
        }

        @Override
        public String toString() {
            if (esEtiqueta)
                return etiquetaNombre + ":";
            String op1Str = (operando1 == null) ? "-" : operando1;
            String op2Str = (operando2 == null) ? "-" : operando2;
            return String.format("(-1) %s, %s, %s", operador, op1Str, op2Str);
        }

        public String toFinalString(int nuevoIndice, String o1T, String o2T) {
            if (esEtiqueta)
                return etiquetaNombre + ":";
            String op1Final = (o1T == null) ? "-" : o1T;
            String op2Final = (o2T == null) ? "-" : o2T;
            return String.format("(%d) %s, %s, %s", nuevoIndice, operador, op1Final, op2Final);
        }

        public String toDebugString() {
            if (esEtiqueta)
                return etiquetaNombre + ":";
            String op1Str = (operando1 == null) ? "-" : operando1;
            String op2Str = (operando2 == null) ? "-" : operando2;
            return String.format("(%d) %s, %s, %s", indiceOriginal, operador, op1Str, op2Str)
                    + (eliminada ? " [ELIM]" : "") + " [L:" + loopDepth + "]";
        }
    }

    private static class BasicBlock {
        static int nextId = 0;
        int id;
        List<Instruccion> instrucciones = new ArrayList<>();
        Set<BasicBlock> sucesores = new HashSet<>();
        Set<BasicBlock> predecesores = new HashSet<>();
        boolean esAlcanzable = false;
        boolean eliminada = false;

        Set<Object> use = new HashSet<>();
        Set<Object> def = new HashSet<>();
        Set<Object> liveIn = new HashSet<>();
        Set<Object> liveOut = new HashSet<>();

        public BasicBlock() {
            this.id = nextId++;
        }

        public Instruccion getPrimeraInstruccion() {
            return instrucciones.isEmpty() ? null : instrucciones.get(0);
        }

        public Instruccion getUltimaInstruccion() {
            return instrucciones.isEmpty() ? null : instrucciones.get(instrucciones.size() - 1);
        }

        public void addInstruccion(Instruccion instr) {
            instrucciones.add(instr);
            instr.bloquePadre = this;

        }

        public void desvincular() {
            for (BasicBlock suc : sucesores)
                suc.predecesores.remove(this);
            for (BasicBlock pred : predecesores)
                pred.sucesores.remove(this);
            sucesores.clear();
            predecesores.clear();
            this.eliminada = true;
            this.esAlcanzable = false;

        }

        public void calculateUseDef(OptimizadorCI opt) {
            use.clear();
            def.clear();
            Set<Object> definedInBlock = new HashSet<>();

            for (Instruccion instr : instrucciones) {
                if (instr.eliminada || instr.esEtiqueta)
                    continue;

                List<Object> currentUses = opt.getUsos(instr);
                for (Object u : currentUses) {

                    if (!definedInBlock.contains(u)) {
                        use.add(u);
                    }
                }

                Object definition = opt.getDefinicion(instr);

                if (definition != null) {

                    def.add(definition);

                    definedInBlock.add(definition);
                }
            }
        }
    }

    private static class Funcion {
        String nombre;
        List<Instruccion> instruccionesPlanas = new ArrayList<>();
        List<BasicBlock> bloques = new ArrayList<>();
        Map<String, BasicBlock> mapaEtiquetas = new HashMap<>();
        BasicBlock bloqueEntrada = null;
        boolean tieneEfectosSecundarios = false;
        int numParametros = 0;
        int tamanoEstimado = 0;
        Map<String, Funcion> mapaFuncionesGlobal;

        public Funcion(String n, Map<String, Funcion> mapaGlobal) {
            this.nombre = n;
            this.mapaFuncionesGlobal = mapaGlobal;
        }

        void analizar() {
            this.tieneEfectosSecundarios = false;
            this.numParametros = 0;
            this.tamanoEstimado = 0;
            Set<String> fx = new HashSet<>(Arrays.asList("PRINT", "PRINTLN", "READ", "malloc"));

            List<Instruccion> listaAAnalizar = new ArrayList<>();
            if (bloques != null && !bloques.isEmpty()) {
                for (BasicBlock bb : bloques) {
                    if (bb.esAlcanzable) {
                        for (Instruccion i : bb.instrucciones) {
                            if (!i.eliminada)
                                listaAAnalizar.add(i);
                        }
                    }
                }
            } else {
                listaAAnalizar = this.instruccionesPlanas;
            }

            for (Instruccion i : listaAAnalizar) {
                if (i.eliminada)
                    continue;
                tamanoEstimado++;
                if (fx.contains(i.operador))
                    this.tieneEfectosSecundarios = true;
                if ("param_load".equals(i.operador))
                    try {
                        this.numParametros = Math.max(this.numParametros, Integer.parseInt(i.operando2));
                    } catch (Exception e) {
                    }
                if ("CALL".equals(i.operador)) {
                    this.tieneEfectosSecundarios = true;
                    if (mapaFuncionesGlobal != null) {
                        Funcion callee = mapaFuncionesGlobal.get(i.operando1);
                        if (callee != null && callee != this) {
                            if (callee.tieneEfectosSecundarios)
                                this.tieneEfectosSecundarios = true;
                        } else if (callee == this) {
                            this.tieneEfectosSecundarios = true;
                        }
                    }
                }

                // CORRECCION: Detectar asignaciones a punteros Y variables de usuario ($) como
                // efectos secundarios
                if ("=".equals(i.operador) && i.operando1 != null) {
                    if (i.operando1.startsWith("*") || i.operando1.startsWith("$") || i.operando1.startsWith("@")) {
                        this.tieneEfectosSecundarios = true;
                    }
                }
            }
        }
    }

    private final List<Instruccion> instruccionesMainPlanas = new ArrayList<>();
    private final List<BasicBlock> bloquesMain = new ArrayList<>();
    private final Map<String, Funcion> mapaFunciones = new HashMap<>();
    private final Map<String, BasicBlock> mapaEtiquetasMain = new HashMap<>();
    private final Map<Integer, Instruccion> mapaIndicesOriginales = new HashMap<>();
    private final String archivoEntrada, archivoSalida;
    private int nextTempId = 0;

    public OptimizadorCI(String archivoCI) {
        this.archivoEntrada = archivoCI;
        this.archivoSalida = archivoCI.replace(".ci", ".cio");
    }

    public void optimizar() {
        if (!leerYParsear())
            return;

        construirBloques(instruccionesMainPlanas, bloquesMain, mapaEtiquetasMain);
        if (!bloquesMain.isEmpty())
            bloquesMain.get(0).esAlcanzable = true;
        instruccionesMainPlanas.clear();

        for (Funcion f : mapaFunciones.values()) {

            construirBloques(f.instruccionesPlanas, f.bloques, f.mapaEtiquetas);
            f.instruccionesPlanas.clear();
            if (!f.bloques.isEmpty()) {
                f.bloqueEntrada = f.bloques.get(0);
                f.bloqueEntrada.esAlcanzable = true;
            }
        }

        identificarBuclesSimples(bloquesMain);
        mapaFunciones.values().forEach(f -> identificarBuclesSimples(f.bloques));

        int paseGlobal = 0;
        boolean cambiosGlobales;
        do {
            paseGlobal++;

            cambiosGlobales = false;

            for (Funcion f : mapaFunciones.values()) {
                boolean cambioFunc = optimizarFlujoInstrucciones(f.bloques, f.mapaEtiquetas, f.nombre);

                cambiosGlobales |= cambioFunc;
            }

            cambiosGlobales |= optimizarFlujoInstrucciones(bloquesMain, mapaEtiquetasMain, "main");

            mapaFunciones.values().forEach(Funcion::analizar);

            boolean cambioInliningMain = aplicarInlining(bloquesMain);
            if (cambioInliningMain) {

                List<Instruccion> planas = new ArrayList<>();
                bloquesMain.forEach(bb -> bb.instrucciones.stream().filter(i -> !i.eliminada).forEach(planas::add));

                construirBloques(planas, bloquesMain, mapaEtiquetasMain);
                if (!bloquesMain.isEmpty())
                    bloquesMain.get(0).esAlcanzable = true;

                identificarBuclesSimples(bloquesMain);
            }

            boolean cambioInliningFunc = false;
            for (Funcion f : mapaFunciones.values()) {

                if (!mapaFunciones.containsValue(f))
                    continue;

                boolean cambioFunc = aplicarInlining(f.bloques);
                if (cambioFunc) {

                    List<Instruccion> planas = new ArrayList<>();
                    f.bloques.forEach(bb -> bb.instrucciones.stream().filter(i -> !i.eliminada).forEach(planas::add));

                    construirBloques(planas, f.bloques, f.mapaEtiquetas);
                    if (!f.bloques.isEmpty()) {
                        f.bloqueEntrada = f.bloques.get(0);
                        f.bloqueEntrada.esAlcanzable = true;
                    }
                    identificarBuclesSimples(f.bloques);
                    cambioInliningFunc = true;
                }
            }

            boolean cambioInlining = cambioInliningMain || cambioInliningFunc;

            cambiosGlobales |= cambioInlining;

        } while (cambiosGlobales && paseGlobal < 20);

        limpiezaFinalExtrema();

        escribirArchivoOptimizado();

    }

    private void construirBloques(List<Instruccion> instrucciones, List<BasicBlock> listaBloques,
            Map<String, BasicBlock> mapaEtiquetas) {
        listaBloques.clear();
        mapaEtiquetas.clear();
        BasicBlock.nextId = 0;
        if (instrucciones.isEmpty())
            return;

        Set<Integer> leaders = new HashSet<>();
        leaders.add(0);
        Map<String, Integer> tempLabelMap = new HashMap<>();
        for (int i = 0; i < instrucciones.size(); i++)
            if (instrucciones.get(i).esEtiqueta)
                tempLabelMap.put(instrucciones.get(i).etiquetaNombre, i);

        for (int i = 0; i < instrucciones.size(); i++) {
            Instruccion instr = instrucciones.get(i);
            String targetLabel = null;
            boolean esSalto = false;
            if ("goto".equals(instr.operador)) {
                targetLabel = instr.operando1;
                esSalto = true;
            } else if (instr.operador != null && instr.operador.startsWith("if")) {
                targetLabel = instr.operando2;
                esSalto = true;
            } else if ("return".equals(instr.operador)) {
                esSalto = true;
            }
            if (targetLabel != null && tempLabelMap.containsKey(targetLabel))
                leaders.add(tempLabelMap.get(targetLabel));
            if (esSalto && i + 1 < instrucciones.size())
                leaders.add(i + 1);
        }
        List<Integer> sortedLeaders = new ArrayList<>(leaders);
        Collections.sort(sortedLeaders);

        Map<Integer, BasicBlock> leaderIdxToBlock = new HashMap<>();
        BasicBlock currentBB = null;
        for (int leaderIdx : sortedLeaders) {
            currentBB = new BasicBlock();
            listaBloques.add(currentBB);
            leaderIdxToBlock.put(leaderIdx, currentBB);

            if (instrucciones.get(leaderIdx).esEtiqueta) {
                mapaEtiquetas.put(instrucciones.get(leaderIdx).etiquetaNombre, currentBB);
            }
        }

        currentBB = null;
        for (int i = 0; i < instrucciones.size(); i++) {
            if (leaderIdxToBlock.containsKey(i)) {
                currentBB = leaderIdxToBlock.get(i);
            }
            if (currentBB != null) {
                currentBB.addInstruccion(instrucciones.get(i));
            }
        }

        for (int i = 0; i < listaBloques.size(); i++) {
            BasicBlock current = listaBloques.get(i);
            Instruccion last = current.getUltimaInstruccion();
            if (last == null)
                continue;

            if ("goto".equals(last.operador)) {
                BasicBlock t = mapaEtiquetas.get(last.operando1);
                if (t != null) {
                    current.sucesores.add(t);
                    t.predecesores.add(current);
                }
            } else if (last.operador != null && last.operador.startsWith("if")) {
                BasicBlock t = mapaEtiquetas.get(last.operando2);
                if (t != null) {
                    current.sucesores.add(t);
                    t.predecesores.add(current);
                }

                if (i + 1 < listaBloques.size()) {
                    BasicBlock f = listaBloques.get(i + 1);
                    current.sucesores.add(f);
                    f.predecesores.add(current);
                }
            } else if (!"return".equals(last.operador)) {

                if (i + 1 < listaBloques.size()) {
                    BasicBlock f = listaBloques.get(i + 1);
                    current.sucesores.add(f);
                    f.predecesores.add(current);
                }
            }
        }
    }

    private void identificarBuclesSimples(List<BasicBlock> bloques) {
        if (bloques.isEmpty())
            return;
        bloques.forEach(bb -> bb.instrucciones.forEach(i -> i.loopDepth = 0));
        Map<BasicBlock, Set<BasicBlock>> backEdges = new HashMap<>();
        Set<BasicBlock> visitados = new HashSet<>(), enStack = new HashSet<>();

        Consumer<BasicBlock> dfs = new Consumer<>() {
            @Override
            public void accept(BasicBlock u) {
                visitados.add(u);
                enStack.add(u);
                for (BasicBlock v : u.sucesores) {
                    if (v == null)
                        continue;
                    if (!visitados.contains(v)) {
                        accept(v);
                    } else if (enStack.contains(v)) {
                        backEdges.computeIfAbsent(v, k -> new HashSet<>()).add(u);
                    }
                }
                enStack.remove(u);
            }
        };

        for (BasicBlock bb : bloques)
            if (!visitados.contains(bb) && (bb.predecesores.isEmpty() || bb.esAlcanzable))
                dfs.accept(bb);

        for (Map.Entry<BasicBlock, Set<BasicBlock>> entry : backEdges.entrySet()) {
            BasicBlock header = entry.getKey();
            Set<BasicBlock> tails = entry.getValue();
            Stack<BasicBlock> stack = new Stack<>();
            Set<BasicBlock> loopNodes = new HashSet<>();
            loopNodes.add(header);
            tails.forEach(stack::push);
            while (!stack.isEmpty()) {
                BasicBlock n = stack.pop();
                if (n != null && !loopNodes.contains(n)) {
                    loopNodes.add(n);
                    for (BasicBlock pred : n.predecesores)
                        if (pred != null)
                            stack.push(pred);
                }
            }
            for (BasicBlock bb : loopNodes)
                bb.instrucciones.forEach(i -> i.loopDepth++);
        }
    }

    private void runLivenessAnalysis(List<BasicBlock> bloques) {
        if (bloques.isEmpty())
            return;

        for (BasicBlock bb : bloques) {
            if (bb.esAlcanzable && !bb.eliminada) {
                bb.calculateUseDef(this);
            }

            bb.liveIn.clear();
            bb.liveOut.clear();
        }

        boolean changedInPass;
        int passes = 0;
        final int MAX_LIVENESS_PASSES = bloques.size() * 3 + 10;

        do {
            changedInPass = false;
            passes++;

            for (int i = bloques.size() - 1; i >= 0; i--) {
                BasicBlock bb = bloques.get(i);
                if (bb.eliminada || !bb.esAlcanzable)
                    continue;

                Set<Object> newLiveOut = new HashSet<>();
                for (BasicBlock successor : bb.sucesores) {
                    if (successor != null && !successor.eliminada) {

                        newLiveOut.addAll(successor.liveIn);
                    }
                }

                Set<Object> newLiveIn = new HashSet<>(newLiveOut);
                newLiveIn.removeAll(bb.def);
                newLiveIn.addAll(bb.use);

                if (!bb.liveOut.equals(newLiveOut) || !bb.liveIn.equals(newLiveIn)) {
                    bb.liveOut = newLiveOut;
                    bb.liveIn = newLiveIn;
                    changedInPass = true;
                }
            }

            if (passes > MAX_LIVENESS_PASSES) {

                break;
            }
        } while (changedInPass);

    }

    private void computeLiveOut(List<BasicBlock> bloques) {
        if (bloques.isEmpty())
            return;
        boolean changed;

        for (BasicBlock bb : bloques) {
            bb.liveOut.clear();
        }

        int passes = 0;
        final int MAX_PASSES = bloques.size() * 2;

        do {
            changed = false;
            passes++;

            for (int i = bloques.size() - 1; i >= 0; i--) {
                BasicBlock bb = bloques.get(i);
                if (bb.eliminada || !bb.esAlcanzable)
                    continue;

                Set<Object> newLiveOut = new HashSet<>();

                for (BasicBlock successor : bb.sucesores) {
                    if (successor == null || successor.eliminada)
                        continue;

                    Set<Object> successorLiveIn = new HashSet<>(successor.liveOut);

                    Set<Object> successorDef = new HashSet<>();
                    Set<Object> successorUse = new HashSet<>();

                    for (int j = successor.instrucciones.size() - 1; j >= 0; j--) {
                        Instruccion instr = successor.instrucciones.get(j);
                        if (instr.eliminada || instr.esEtiqueta)
                            continue;

                        Object def = getDefinicion(instr);
                        Integer indexDef = (instr.indiceOriginal != -1 && !esInstruccionCriticaParaDefinicion(instr))
                                ? instr.indiceOriginal
                                : null;

                        if (def != null)
                            successorLiveIn.remove(def);
                        if (indexDef != null)
                            successorLiveIn.remove(indexDef);

                        successorLiveIn.addAll(getUsos(instr));

                    }

                    newLiveOut.addAll(successorLiveIn);
                }

                if (!bb.liveOut.equals(newLiveOut)) {
                    bb.liveOut = newLiveOut;
                    changed = true;
                }
            }
            if (passes > MAX_PASSES) {

                break;
            }
        } while (changed);

    }

    private boolean optimizarFlujoInstrucciones(List<BasicBlock> bloques, Map<String, BasicBlock> mapaEtiquetas,
            String ownerName) {
        boolean cambioTotal = false;
        boolean cambiosEnPase;
        int subPase = 0;

        do {
            subPase++;
            cambiosEnPase = false;

            cambiosEnPase |= eliminarBloquesInaccesibles(bloques);

            for (BasicBlock bb : bloques) {
                if (bb.esAlcanzable && !bb.eliminada) {

                    boolean cambioLocal = optimizarBloque(bb);
                    if (cambioLocal) {
                        cambiosEnPase = true;
                    }
                }
            }

            if (cambiosEnPase || subPase == 1) {
                runLivenessAnalysis(bloques);
            }

            boolean cambioDCE = false;
            for (int i = bloques.size() - 1; i >= 0; i--) {
                BasicBlock bb = bloques.get(i);
                if (bb.esAlcanzable && !bb.eliminada) {

                    cambioDCE |= eliminarCodigoMuertoBloque(bb);
                }
            }
            if (cambioDCE)
                cambiosEnPase = true;

            cambiosEnPase |= simplificarSaltos(bloques, mapaEtiquetas);

            if (cambiosEnPase)
                cambioTotal = true;

        } while (cambiosEnPase && subPase < 100);

        return cambioTotal;
    }

    private boolean optimizarBloque(BasicBlock bb) {

        boolean cambios = false, cambiosPase;
        int pase = 0;
        do {
            pase++;
            cambiosPase = false;
            cambiosPase |= plegamientoConstantesBloque(bb.instrucciones);
            cambiosPase |= propagacionCopiasBloque(bb.instrucciones);

            boolean cambioCSE = eliminarSubexpresionesComunesBloque(bb.instrucciones);
            if (cambioCSE)
                cambiosPase = true;

            if (cambiosPase)
                cambios = true;
        } while (cambiosPase && pase < 100);

        return cambios;
    }

    private boolean plegamientoConstantesBloque(List<Instruccion> instrucciones) {
        boolean cambios = false;

        Map<Integer, String> valoresIdx = new HashMap<>();

        Map<String, String> valoresVar = new HashMap<>();

        for (Instruccion instr : instrucciones) {

            if (instr.eliminada || instr.esEtiqueta)
                continue;

            Object def = getDefinicion(instr);
            if (def instanceof String) {
                valoresVar.remove((String) def);
            }

            String op1ValOriginal = instr.operando1;
            String op2ValOriginal = instr.operando2;

            String op1Val = instr.operando1;
            String op2Val = instr.operando2;

            boolean op1EsUso = !(instr.operador != null
                    && (instr.operador.equals("=") || instr.operador.equals("param_load")
                            || instr.operador.equals("malloc") || instr.operador.equals("READ")))
                    || esReferencia(instr.operando1);

            boolean op2EsUso = instr.operando2 != null && !instr.operando2.equals("-");

            if (op1EsUso && op1Val != null) {
                if (esVariable(op1Val) && valoresVar.containsKey(op1Val)) {
                    op1Val = valoresVar.get(op1Val);
                } else if (esReferenciaSimple(op1Val)) {
                    try {
                        int idx = Integer.parseInt(op1Val.replaceAll("[()* ]", ""));
                        if (valoresIdx.containsKey(idx)) {
                            op1Val = valoresIdx.get(idx);
                        }
                    } catch (Exception e) {
                    }
                }
            }

            if (op2EsUso && op2Val != null) {
                if (esVariable(op2Val) && valoresVar.containsKey(op2Val)) {
                    op2Val = valoresVar.get(op2Val);
                } else if (esReferenciaSimple(op2Val)) {
                    try {
                        int idx = Integer.parseInt(op2Val.replaceAll("[()* ]", ""));
                        if (valoresIdx.containsKey(idx)) {
                            op2Val = valoresIdx.get(idx);
                        }
                    } catch (Exception e) {
                    }
                }
            }

            boolean simplificadoAlgebraicamente = false;
            String valorSimplificado = null;

            if (instr.operador != null && !esInstruccionCritica(instr) && instr.indiceOriginal != -1) {
                double num1 = parseDoubleSeguro(op1Val);
                double num2 = parseDoubleSeguro(op2Val);
                boolean op1EsNumero = !Double.isNaN(num1);
                boolean op2EsNumero = !Double.isNaN(num2);

                switch (instr.operador) {
                    case "+":

                        if (op1EsNumero && num1 == 0 && op2ValOriginal != null && !"-".equals(op2ValOriginal)) {
                            valorSimplificado = op2ValOriginal;
                            simplificadoAlgebraicamente = true;

                        } else if (op2EsNumero && num2 == 0 && op1ValOriginal != null && !"-".equals(op1ValOriginal)) {
                            valorSimplificado = op1ValOriginal;
                            simplificadoAlgebraicamente = true;
                        }
                        break;
                    case "-":

                        if (op2EsNumero && num2 == 0 && op1ValOriginal != null && !"-".equals(op1ValOriginal)) {
                            valorSimplificado = op1ValOriginal;
                            simplificadoAlgebraicamente = true;

                        } else if (op1Val != null && op1Val.equals(op2Val) && !op1Val.equals("-")) {

                            valorSimplificado = "0";
                            simplificadoAlgebraicamente = true;
                        }
                        break;
                    case "*":
                        if (op1EsNumero) {

                            if (num1 == 1 && op2ValOriginal != null && !"-".equals(op2ValOriginal)) {
                                valorSimplificado = op2ValOriginal;
                                simplificadoAlgebraicamente = true;

                            } else if (num1 == 0) {
                                valorSimplificado = "0";
                                simplificadoAlgebraicamente = true;
                            }
                        } else if (op2EsNumero) {

                            if (num2 == 1 && op1ValOriginal != null && !"-".equals(op1ValOriginal)) {
                                valorSimplificado = op1ValOriginal;
                                simplificadoAlgebraicamente = true;

                            } else if (num2 == 0) {
                                valorSimplificado = "0";
                                simplificadoAlgebraicamente = true;
                            }
                        }
                        break;
                    case "/":

                        if (op2EsNumero && num2 != 0) {

                            if (num2 == 1 && op1ValOriginal != null && !"-".equals(op1ValOriginal)) {
                                valorSimplificado = op1ValOriginal;
                                simplificadoAlgebraicamente = true;

                            } else if (op1EsNumero && num1 == 0) {
                                valorSimplificado = "0";
                                simplificadoAlgebraicamente = true;
                            }

                        } else if (op1Val != null && op1Val.equals(op2Val) && !op1Val.equals("-")
                                && !(op1EsNumero && num1 == 0)) {
                            valorSimplificado = "1";
                            simplificadoAlgebraicamente = true;
                        }
                        break;
                }
            }

            if (simplificadoAlgebraicamente) {

                valoresIdx.put(instr.indiceOriginal, valorSimplificado);

                instr.operador = "noop";
                instr.operando1 = valorSimplificado;
                instr.operando2 = null;
                instr.eliminada = true;
                cambios = true;

                propagarValor(instrucciones, instr.indiceOriginal, valorSimplificado);
                continue;
            }

            if (instr.operador != null && instr.operador.equals("*") && !esInstruccionCritica(instr)) {

                boolean op1EsDos = esValorNumericoOBooleano(op1Val) && parseDoubleSeguro(op1Val) == 2.0;
                boolean op2EsDos = esValorNumericoOBooleano(op2Val) && parseDoubleSeguro(op2Val) == 2.0;
                String varOp = null;

                if (op1EsDos && !esValor(op2ValOriginal) && op2ValOriginal != null && !"-".equals(op2ValOriginal)) {
                    varOp = op2ValOriginal;
                } else if (op2EsDos && !esValor(op1ValOriginal) && op1ValOriginal != null
                        && !"-".equals(op1ValOriginal)) {
                    varOp = op1ValOriginal;
                }

                if (varOp != null) {

                    instr.operador = "+";
                    instr.operando1 = varOp;
                    instr.operando2 = varOp;

                    op1Val = varOp;
                    op2Val = varOp;

                    cambios = true;

                }
            }

            if (instr.operador != null && !esInstruccionCritica(instr) && instr.indiceOriginal != -1
                    && esValor(op1Val)
                    && (instr.operando2 == null || "-".equals(instr.operando2) || esValor(op2Val)))

            {
                String res = calcular(instr.operador, op1Val, op2Val);
                if (res != null) {
                    valoresIdx.put(instr.indiceOriginal, res);
                    instr.operador = "const";
                    instr.operando1 = res;
                    instr.operando2 = null;
                    instr.eliminada = true;
                    cambios = true;

                    propagarValor(instrucciones, instr.indiceOriginal, res);
                    continue;
                }
            } else if (instr.indiceOriginal != -1 && !valoresIdx.containsKey(instr.indiceOriginal)) {

            }

            if (instr.operador != null && instr.operador.equals("=") && esVariable(instr.operando1)
                    && !esReferencia(instr.operando1)) {
                String valorAAlmacenar = null;

                if (op2Val != null && !"-".equals(op2Val)) {
                    valorAAlmacenar = op2Val;
                }

                if (valorAAlmacenar != null) {
                    valoresVar.put(instr.operando1, valorAAlmacenar);
                } else {

                    valoresVar.remove(instr.operando1);
                }
            }

        }

        return cambios;
    }

    private boolean propagacionCopiasBloque(List<Instruccion> instrucciones) {
        boolean cambios = false;
        Map<String, String> copias = new HashMap<>();

        for (Instruccion instr : instrucciones) {
            if (instr.eliminada)
                continue;

            Object def = getDefinicion(instr);
            if (def instanceof String) {
                String defVar = (String) def;
                copias.remove(defVar);

                copias.entrySet().removeIf(entry -> entry.getValue().equals(defVar));
            }

            boolean op1EsUso = !("=".equals(instr.operador) || "param_load".equals(instr.operador)
                    || "malloc".equals(instr.operador) || "READ".equals(instr.operador))
                    || esReferencia(instr.operando1);
            boolean op2EsUso = true;

            if (op1EsUso && esVariable(instr.operando1) && copias.containsKey(instr.operando1)) {
                String valorNuevo = copias.get(instr.operando1);

                if (instr.operando1 != null && !instr.operando1.equals(valorNuevo)) {
                    instr.operando1 = valorNuevo;
                    cambios = true;
                }
            }

            if (op2EsUso && esVariable(instr.operando2) && copias.containsKey(instr.operando2)) {
                String valorNuevo = copias.get(instr.operando2);

                if (instr.operando2 != null && !instr.operando2.equals(valorNuevo)) {
                    instr.operando2 = valorNuevo;
                    cambios = true;
                }
            }

            if ("=".equals(instr.operador) && esVariable(instr.operando1) && !esReferencia(instr.operando1)) {
                if (esValor(instr.operando2) || (esVariable(instr.operando2) && !esReferencia(instr.operando2))) {

                    if (instr.operando1 != null && !instr.operando1.equals(instr.operando2)) {
                        copias.put(instr.operando1, instr.operando2);
                    }
                }
            }
        }
        return cambios;
    }

    private boolean eliminarParamsHuerfanosGlobal() {
        boolean cambios = false;
        for (Funcion f : mapaFunciones.values()) {
            if (mapaFunciones.containsValue(f)) {
                cambios |= eliminarParamsHuerfanos(f.bloques);
            }
        }
        cambios |= eliminarParamsHuerfanos(bloquesMain);
        return cambios;
    }

    private boolean eliminarParamsHuerfanos(List<BasicBlock> bloques) {
        boolean cambios = false;
        List<Instruccion> todas = new ArrayList<>();
        for (BasicBlock bb : bloques) {
            if (bb.esAlcanzable && !bb.eliminada) {
                bb.instrucciones.stream().filter(i -> !i.eliminada).forEach(todas::add);
            }
        }

        boolean callEncontrado = false;
        int paramsEsperados = 0;

        for (int i = todas.size() - 1; i >= 0; i--) {
            Instruccion instr = todas.get(i);

            if ("CALL".equals(instr.operador)) {

                callEncontrado = true;
                try {
                    paramsEsperados = Integer.parseInt(instr.operando2);
                } catch (Exception e) {
                    paramsEsperados = 0;
                    callEncontrado = false;
                }
            }

            else if ("param".equals(instr.operador)) {

                if (callEncontrado) {

                    paramsEsperados--;
                    if (paramsEsperados == 0) {
                        callEncontrado = false;
                    }
                } else {

                    instr.eliminada = true;
                    cambios = true;
                }
            }

            else if (callEncontrado && (instr.esEtiqueta || instr.operador.startsWith("if")
                    || "goto".equals(instr.operador) || "return".equals(instr.operador))) {

                callEncontrado = false;
                paramsEsperados = 0;
            }

        }

        return cambios;
    }

    private boolean eliminarCodigoMuertoBloque(BasicBlock bb) {
        List<Instruccion> lista = bb.instrucciones;
        boolean cambios = false;

        Set<Object> vivasEnPuntoActual = new HashSet<>(bb.liveOut);

        for (int i = lista.size() - 1; i >= 0; i--) {
            Instruccion instr = lista.get(i);
            if (instr.eliminada || instr.esEtiqueta)
                continue;

            Object definicion = getDefinicion(instr);
            List<Object> usos = getUsos(instr);
            Integer indiceIntermedio = null;

            if (definicion == null && instr.indiceOriginal != -1 && !esInstruccionCritica(instr)
                    && !"=".equals(instr.operador)) {
                indiceIntermedio = instr.indiceOriginal;
            }

            boolean esCritica = esInstruccionCritica(instr);
            boolean outputVivo = false;

            if (definicion != null && vivasEnPuntoActual.contains(definicion)) {
                outputVivo = true;
            } else if (indiceIntermedio != null && vivasEnPuntoActual.contains(indiceIntermedio)) {
                outputVivo = true;
                definicion = indiceIntermedio;
            }

            boolean esVariableUsuario = false;
            if (definicion instanceof String) {
                String defStr = (String) definicion;
                if (defStr.startsWith("$") || defStr.startsWith("@") || defStr.startsWith("#")) {
                    esVariableUsuario = true;
                }
            }

            if (!esCritica && !outputVivo && !esVariableUsuario) {
                instr.eliminada = true;
                cambios = true;
            } else {
                if (definicion != null) {
                    vivasEnPuntoActual.remove(definicion);
                }
                vivasEnPuntoActual.addAll(usos);
            }
        }

        return cambios;
    }

    private boolean simplificarSaltos(List<BasicBlock> bloques, Map<String, BasicBlock> mapaEtiquetas) {
        boolean cambios = false;
        for (BasicBlock bb : bloques) {
            if (bb.eliminada || !bb.esAlcanzable || bb.instrucciones.isEmpty())
                continue;
            Instruccion ultima = bb.getUltimaInstruccion();
            if (ultima.eliminada || !ultima.operador.startsWith("if"))
                continue;

            String condValStr = ultima.operando1;
            boolean condEsValor = esValor(condValStr);

            if (!condEsValor && !esVariable(condValStr) && !esReferenciaSimple(condValStr)) {
                Funcion funcCond = getFuncionByName(condValStr);
                if (funcCond != null && !funcCond.tieneEfectosSecundarios) {

                    Map<String, String> memSimulada = simularValoresBloque(bb);
                    List<String> args = new ArrayList<>();

                    List<Instruccion> params = buscarParamsPreviosInline(bb.instrucciones, bb.instrucciones.size() - 1,
                            funcCond.numParametros);

                    if (params != null) {
                        boolean todosParamsResueltos = true;
                        for (Instruccion p : params) {
                            String val = p.operando1;
                            if (esVariable(val)) {
                                val = memSimulada.get(val);
                            }
                            if (val != null && esValor(val)) {
                                args.add(val);
                            } else {
                                todosParamsResueltos = false;
                                break;
                            }
                        }

                        if (todosParamsResueltos) {
                            String evalResult = evaluarFuncionConConstantes(funcCond, args);
                            if (evalResult != null
                                    && (evalResult.equalsIgnoreCase("true") || evalResult.equalsIgnoreCase("false"))) {

                                condValStr = evalResult;
                                condEsValor = true;
                                params.forEach(p -> p.eliminada = true);
                                cambios = true;
                            }
                        }
                    }

                }
            }

            if (condEsValor) {
                try {
                    boolean cond = parseBool(condValStr);
                    boolean saltaSiTrue = ultima.operador.equals("if_true");
                    BasicBlock target = mapaEtiquetas.get(ultima.operando2);
                    BasicBlock fallthrough = null;
                    for (BasicBlock suc : bb.sucesores) {
                        if (suc != target) {
                            fallthrough = suc;
                            break;
                        }
                    }

                    if (cond == saltaSiTrue) {

                        ultima.operador = "goto";
                        ultima.operando1 = ultima.operando2;
                        ultima.operando2 = null;
                        if (fallthrough != null) {
                            bb.sucesores.remove(fallthrough);
                            fallthrough.predecesores.remove(bb);
                        }
                        cambios = true;
                    } else {

                        ultima.eliminada = true;
                        if (target != null) {
                            bb.sucesores.remove(target);
                            target.predecesores.remove(bb);
                        }
                        cambios = true;
                    }
                } catch (Exception e) {

                }
            }
        }
        return cambios;
    }

    private boolean eliminarBloquesInaccesibles(List<BasicBlock> bloques) {
        if (bloques.isEmpty())
            return false;
        boolean cambios = false;
        Set<BasicBlock> alcanzables = new HashSet<>();
        Queue<BasicBlock> worklist = new LinkedList<>();
        BasicBlock entrada = bloques.get(0);
        if (entrada != null) {
            alcanzables.add(entrada);
            worklist.add(entrada);
            entrada.esAlcanzable = true;
        }

        while (!worklist.isEmpty()) {
            BasicBlock actual = worklist.poll();
            for (BasicBlock sucesor : actual.sucesores) {
                if (sucesor != null && !alcanzables.contains(sucesor)) {
                    alcanzables.add(sucesor);
                    worklist.add(sucesor);
                    sucesor.esAlcanzable = true;
                }
            }
        }

        for (BasicBlock bb : bloques) {
            if (!alcanzables.contains(bb) && !bb.eliminada && bb.esAlcanzable) {

                bb.desvincular();
                bb.instrucciones.forEach(i -> i.eliminada = true);
                cambios = true;
            } else if (alcanzables.contains(bb) && !bb.esAlcanzable) {
                bb.esAlcanzable = true;
                cambios = true;
            }
        }
        return cambios;
    }

    private boolean aplicarInlining(List<BasicBlock> listaBloques) {
        boolean cambios = false;

        List<BasicBlock> bloquesAProcesar = new ArrayList<>(listaBloques);

        for (BasicBlock bb : bloquesAProcesar) {
            if (bb.eliminada || !bb.esAlcanzable)
                continue;

            for (int i = 0; i < bb.instrucciones.size(); i++) {
                Instruccion instr = bb.instrucciones.get(i);
                if (instr.eliminada || !"CALL".equals(instr.operador))
                    continue;

                Funcion func = getFuncionByName(instr.operando1);

                boolean esRecursiva = false;
                if (func != null) {

                    for (BasicBlock b : func.bloques) {
                        for (Instruccion i_rec : b.instrucciones) {
                            if ("CALL".equals(i_rec.operador) && (i_rec.operando1.equals(func.nombre)
                                    || i_rec.operando1.equals("_" + func.nombre))) {
                                esRecursiva = true;
                                break;
                            }
                        }
                        if (esRecursiva)
                            break;
                    }
                }

                if (func == null || func.bloques == listaBloques || esRecursiva) {

                    continue;
                }
                int numParams;
                try {
                    numParams = Integer.parseInt(instr.operando2);
                } catch (Exception e) {
                    numParams = func.numParametros;
                }
                List<Instruccion> params = buscarParamsPreviosInline(bb.instrucciones, i, numParams);
                if (params == null)
                    continue;

                String callRef = "(" + instr.indiceOriginal + ")";
                List<Instruccion> usosCall = encontrarUsosDelResultadoGlobal(instr.indiceOriginal);

                String resultadoEvaluado = null;

                boolean todosParamsConstantes = params.stream().allMatch(p -> esValor(p.operando1));

                if (todosParamsConstantes && !func.tieneEfectosSecundarios) {

                    List<String> args = params.stream().map(p -> p.operando1).collect(Collectors.toList());
                    resultadoEvaluado = evaluarFuncionConConstantes(func, args);
                }

                if (resultadoEvaluado != null) {

                    params.forEach(p -> p.eliminada = true);

                    for (Instruccion uso : usosCall) {
                        if (!uso.eliminada) {
                            if (callRef.equals(uso.operando1))
                                uso.operando1 = resultadoEvaluado;
                            if (callRef.equals(uso.operando2))
                                uso.operando2 = resultadoEvaluado;
                        }
                    }

                    instr.eliminada = true;
                    cambios = true;
                    continue;
                }

                String valorRetornoConstante = encontrarRetornoConstante(func);
                int costo = func.tamanoEstimado;
                final int UMBRAL_INLINE = 15;

                boolean inlineSimple = func.bloques.size() <= 1 && !func.tieneEfectosSecundarios;

                if ((valorRetornoConstante != null && !func.tieneEfectosSecundarios)
                        || (costo < UMBRAL_INLINE && inlineSimple)) {

                    params.forEach(p -> p.eliminada = true);

                    if (valorRetornoConstante != null) {

                        for (Instruccion uso : usosCall)
                            if (!uso.eliminada) {
                                if (callRef.equals(uso.operando1))
                                    uso.operando1 = valorRetornoConstante;
                                if (callRef.equals(uso.operando2))
                                    uso.operando2 = valorRetornoConstante;
                            }
                        instr.eliminada = true;
                    } else {

                        Map<String, String> renombre = new HashMap<>();
                        List<Instruccion> cuerpoInlinado = prepararCuerpoParaInline(func, params, renombre);

                        if (!cuerpoInlinado.isEmpty()
                                && "return".equals(cuerpoInlinado.get(cuerpoInlinado.size() - 1).operador)) {
                            Instruccion ret = cuerpoInlinado.remove(cuerpoInlinado.size() - 1);
                            String retVal = ret.operando1;
                            if (renombre.containsKey(retVal))
                                retVal = renombre.get(retVal);

                            for (Instruccion uso : usosCall)
                                if (!uso.eliminada) {
                                    if (callRef.equals(uso.operando1))
                                        uso.operando1 = retVal;
                                    if (callRef.equals(uso.operando2))
                                        uso.operando2 = retVal;
                                }
                        }

                        bb.instrucciones.addAll(i, cuerpoInlinado);
                        instr.eliminada = true;

                        i += cuerpoInlinado.size();
                    }
                    cambios = true;
                }

            }
        }
        return cambios;
    }

    private String encontrarRetornoConstante(Funcion func) {
        String valorConstante = null;
        boolean primerReturn = true;
        if (func.bloques == null)
            return null;
        for (BasicBlock bb : func.bloques) {
            for (Instruccion instr : bb.instrucciones) {
                if (!instr.eliminada && "return".equals(instr.operador)) {
                    if (esValor(instr.operando1)) {
                        if (primerReturn) {
                            valorConstante = instr.operando1;
                            primerReturn = false;
                        } else if (valorConstante != null && !valorConstante.equals(instr.operando1))
                            return null;
                    } else
                        return null;
                }
            }
        }
        return valorConstante;
    }

    private List<Instruccion> buscarParamsPreviosInline(List<Instruccion> blockInstrs, int callIdx, int num) {
        if (num == 0)
            return new ArrayList<>();
        List<Instruccion> p = new ArrayList<>();
        int req = num;
        for (int j = callIdx - 1; j >= 0 && req > 0; j--) {
            Instruccion i = blockInstrs.get(j);
            if (i.eliminada)
                continue;
            if ("param".equals(i.operador)) {
                p.add(0, i);
                req--;
            } else if (i.esEtiqueta)
                return null;
            else
                return null;
        }
        return (req == 0) ? p : null;
    }

    private List<Instruccion> prepararCuerpoParaInline(Funcion func, List<Instruccion> paramsCall,
            Map<String, String> renombre) {
        List<Instruccion> cuerpoClonado = new ArrayList<>();
        int paramIdx = 1;
        List<Instruccion> cargasParam = new ArrayList<>();
        func.bloques.stream().flatMap(bb -> bb.instrucciones.stream()).filter(i -> "param_load".equals(i.operador))
                .forEach(cargasParam::add);
        cargasParam.sort(Comparator.comparingInt(i -> {
            try {
                return Integer.parseInt(i.operando2);
            } catch (Exception e) {
                return -1;
            }
        }));
        for (Instruccion pLoad : cargasParam) {
            if (paramIdx - 1 < paramsCall.size()) {
                renombre.put(pLoad.operando1, paramsCall.get(paramIdx - 1).operando1);
                paramIdx++;
            }
        }
        String tempSuffix = "_in" + (nextTempId++);
        for (BasicBlock bb : func.bloques) {
            if (!bb.esAlcanzable && bb != func.bloqueEntrada)
                continue;
            for (Instruccion instr : bb.instrucciones) {
                if (instr.eliminada || "param_load".equals(instr.operador))
                    continue;
                if (instr.operador.startsWith("if") || "goto".equals(instr.operador))
                    continue;
                Instruccion clon = instr.cloneInstruccion();
                if (esVariable(clon.operando1) && renombre.containsKey(clon.operando1))
                    clon.operando1 = renombre.get(clon.operando1);
                if (esVariable(clon.operando2) && renombre.containsKey(clon.operando2))
                    clon.operando2 = renombre.get(clon.operando2);
                Object def = getDefinicion(instr);
                if (def instanceof String && ((String) def).startsWith("$")) {
                    String defVar = (String) def;
                    if (!renombre.containsKey(defVar)) {
                        String n = defVar + tempSuffix;
                        renombre.put(defVar, n);
                        if (defVar.equals(clon.operando1) && "=".equals(clon.operador))
                            clon.operando1 = n;
                    } else {
                        if (defVar.equals(clon.operando1) && "=".equals(clon.operador))
                            clon.operando1 = renombre.get(defVar);
                    }
                }
                cuerpoClonado.add(clon);
            }
        }
        return cuerpoClonado;
    }

    private boolean eliminarFuncionesNoUsadas() {
        Set<String> llamadas = recolectarLlamadasActivas();
        return eliminarFuncionesNoLlamadas(llamadas) | eliminarCallsAFuncionesInexistentes();
    }

    private Set<String> recolectarLlamadasActivas() {
        Set<String> l = new HashSet<>();
        Consumer<List<Instruccion>> r = li -> li.stream().filter(i -> !i.eliminada && "CALL".equals(i.operador))
                .map(i -> i.operando1).filter(Objects::nonNull).forEach(l::add);
        for (BasicBlock bb : bloquesMain)
            r.accept(bb.instrucciones);
        mapaFunciones.values().forEach(f -> f.bloques.forEach(bb -> r.accept(bb.instrucciones)));
        return l;
    }

    private boolean eliminarFuncionesNoLlamadas(Set<String> calls) {
        boolean c = false;
        List<String> elim = new ArrayList<>();
        for (Iterator<Map.Entry<String, Funcion>> it = mapaFunciones.entrySet().iterator(); it.hasNext();) {
            Map.Entry<String, Funcion> e = it.next();
            String n = e.getKey();
            Funcion f = e.getValue();
            if (n.startsWith("_") && calls.contains(n.substring(1)))
                continue;
            if (!n.startsWith("_") && calls.contains("_" + n))
                continue;
            f.analizar();
            if (!calls.contains(n) && !f.tieneEfectosSecundarios) {
                elim.add(n);
                it.remove();
                c = true;
            }
        }

        return c;
    }

    private boolean eliminarCallsAFuncionesInexistentes() {
        final boolean[] cambioDetectadoLocal = { false };
        Consumer<List<Instruccion>> eliminador = l -> {
            for (int i = l.size() - 1; i >= 0; i--) {
                Instruccion in = l.get(i);
                if (!in.eliminada && "CALL".equals(in.operador) && getFuncionByName(in.operando1) == null) {
                    if (!in.eliminada) {

                        in.eliminada = true;
                        try {
                            eliminarParamsPrevios(l, i, Integer.parseInt(in.operando2));
                        } catch (Exception e) {
                            eliminarParamsPrevios(l, i, -1);
                        }
                        cambioDetectadoLocal[0] = true;
                    }
                }
            }
        };
        for (BasicBlock bb : bloquesMain)
            eliminador.accept(bb.instrucciones);
        mapaFunciones.values().forEach(f -> f.bloques.forEach(bb -> eliminador.accept(bb.instrucciones)));

        return cambioDetectadoLocal[0];
    }

    private void eliminarParamsPrevios(List<Instruccion> instrucciones, int callIndex, int numParams) {
        if (numParams == 0)
            return;

        int paramsEliminados = 0;

        for (int j = callIndex - 1; j >= 0; j--) {
            Instruccion instr = instrucciones.get(j);

            if (instr.eliminada)
                continue;

            if ("param".equals(instr.operador)) {

                instr.eliminada = true;
                paramsEliminados++;

                if (numParams > 0 && paramsEliminados == numParams) {
                    break;
                }
            } else {

                break;
            }
        }
    }

    private long contarCallsActivos() {
        long c = 0;
        for (BasicBlock bb : bloquesMain)
            c += bb.instrucciones.stream().filter(i -> !i.eliminada && "CALL".equals(i.operador)).count();
        for (Funcion f : mapaFunciones.values())
            for (BasicBlock bb : f.bloques)
                c += bb.instrucciones.stream().filter(i -> !i.eliminada && "CALL".equals(i.operador)).count();
        return c;
    }

    private boolean eliminarReferenciasAIndicesEliminados() {
        final boolean[] cambioDetectado = { false };
        Set<Integer> elim = new HashSet<>();
        for (BasicBlock bb : bloquesMain)
            for (Instruccion i : bb.instrucciones)
                if (i.eliminada)
                    elim.add(i.indiceOriginal);
        for (Funcion f : mapaFunciones.values())
            for (BasicBlock bb : f.bloques)
                for (Instruccion i : bb.instrucciones)
                    if (i.eliminada)
                        elim.add(i.indiceOriginal);
        if (elim.isEmpty())
            return false;

        Consumer<List<Instruccion>> limpiar = l -> {
            for (Instruccion i : l)
                if (!i.eliminada && (esReferenciaAIndiceEliminado(i.operando1, elim)
                        || esReferenciaAIndiceEliminado(i.operando2, elim))) {
                    if (!i.eliminada) {

                        i.eliminada = true;
                        cambioDetectado[0] = true;
                    }
                }
        };
        for (BasicBlock bb : bloquesMain)
            limpiar.accept(bb.instrucciones);
        for (Funcion f : mapaFunciones.values())
            for (BasicBlock bb : f.bloques)
                limpiar.accept(bb.instrucciones);
        return cambioDetectado[0];
    }

    private long contarInstruccionesEliminadas() {
        long c = 0;
        for (BasicBlock bb : bloquesMain)
            c += bb.instrucciones.stream().filter(i -> i.eliminada).count();
        for (Funcion f : mapaFunciones.values())
            for (BasicBlock bb : f.bloques)
                c += bb.instrucciones.stream().filter(i -> i.eliminada).count();
        return c;
    }

    private boolean eliminarCodigoMuerto(List<BasicBlock> bloques) {

        runLivenessAnalysis(bloques);

        boolean c = false;
        for (int i = bloques.size() - 1; i >= 0; i--) {
            BasicBlock bb = bloques.get(i);
            if (bb.esAlcanzable && !bb.eliminada) {
                c |= eliminarCodigoMuertoBloque(bb);
            }
        }
        return c;
    }

    private List<Instruccion> encontrarUsosDelResultadoGlobal(int idxOrig) {
        List<Instruccion> u = new ArrayList<>();
        Consumer<List<Instruccion>> b = l -> l.stream().filter(
                i -> !i.eliminada && (esReferenciaA(i.operando1, idxOrig) || esReferenciaA(i.operando2, idxOrig)))
                .forEach(u::add);
        for (BasicBlock bb : bloquesMain)
            b.accept(bb.instrucciones);
        mapaFunciones.values().forEach(f -> f.bloques.forEach(bb -> b.accept(bb.instrucciones)));
        return u;
    }

    private List<Instruccion> encontrarUsosDelResultado(int idxOrig, List<Instruccion> lista) {
        List<Instruccion> u = new ArrayList<>();
        lista.stream().filter(
                i -> !i.eliminada && (esReferenciaA(i.operando1, idxOrig) || esReferenciaA(i.operando2, idxOrig)))
                .forEach(u::add);
        return u;
    }

    private boolean parseBool(String s) {
        if (s == null)
            throw new IllegalArgumentException("Bool null");
        if ("true".equalsIgnoreCase(s))
            return true;
        if ("false".equalsIgnoreCase(s))
            return false;
        try {
            return Double.parseDouble(s) != 0;
        } catch (NumberFormatException e) {
            throw new IllegalArgumentException("No bool: " + s);
        }
    }

    private String evaluarFuncionConConstantes(Funcion func, List<String> args) {
        Map<String, String> mem = new HashMap<>();
        Map<Integer, String> res = new HashMap<>();
        BasicBlock currentBB = func.bloqueEntrada;
        int ip = 0;
        int stepCount = 0;

        final int STEP_LIMIT = func.bloques.size() * 100 + 500;

        if (currentBB == null)
            return null;

        Map<String, BasicBlock> etq = func.mapaEtiquetas;

        Function<String, String> resolver = o -> {
            if (o == null || o.isEmpty() || "-".equals(o))
                return o;
            if (esValor(o))
                return o;
            if (esReferenciaSimple(o)) {
                try {
                    int idx = Integer.parseInt(o.replaceAll("[()* ]", ""));
                    return res.get(idx);
                } catch (Exception e) {
                    return null;
                }
            }
            return mem.get(o);
        };

        while (currentBB != null && stepCount < STEP_LIMIT) {
            stepCount++;

            if (ip >= currentBB.instrucciones.size()) {

                Instruccion ultimaReal = null;
                for (int k = currentBB.instrucciones.size() - 1; k >= 0; k--) {
                    if (!currentBB.instrucciones.get(k).esEtiqueta) {
                        ultimaReal = currentBB.instrucciones.get(k);
                        break;
                    }
                }

                BasicBlock nextBB = null;
                if (ultimaReal == null
                        || (!"goto".equals(ultimaReal.operador) && !"return".equals(ultimaReal.operador))) {
                    if (currentBB.sucesores.size() == 1) {
                        nextBB = currentBB.sucesores.iterator().next();

                    } else if (currentBB.sucesores.size() > 1) {

                        return null;
                    } else {

                    }
                } else {

                }

                currentBB = nextBB;
                ip = 0;
                continue;
            }

            Instruccion ins = currentBB.instrucciones.get(ip);

            if (ins.esEtiqueta || "const".equals(ins.operador)) {
                ip++;
                continue;
            }

            String o1 = resolver.apply(ins.operando1);
            String o2 = resolver.apply(ins.operando2);

            BasicBlock targetBB = null;
            boolean saltoRealizado = false;

            switch (ins.operador) {
                case "param_load":
                    try {
                        int idx = Integer.parseInt(ins.operando2) - 1;

                        if (idx >= 0 && idx < args.size()) {
                            mem.put(ins.operando1, args.get(idx));

                        } else {

                            return null;
                        }

                    } catch (Exception e) {

                        return null;
                    }
                    break;

                case "goto":
                    targetBB = etq.get(ins.operando1);

                    saltoRealizado = true;
                    break;

                case "if_false":
                    try {
                        if (o1 == null) {

                            return null;
                        }
                        BasicBlock targetSalto = etq.get(ins.operando2);

                        if (!parseBool(o1)) {
                            targetBB = targetSalto;

                        } else {

                            targetBB = null;
                            for (BasicBlock suc : currentBB.sucesores) {
                                if (suc != targetSalto) {
                                    targetBB = suc;
                                    break;
                                }
                            }

                        }
                        saltoRealizado = true;
                    } catch (Exception e) {

                        return null;
                    }
                    break;

                case "if_true":
                    try {
                        if (o1 == null) {

                            return null;
                        }
                        BasicBlock targetSalto = etq.get(ins.operando2);

                        if (parseBool(o1)) {
                            targetBB = targetSalto;

                        } else {

                            targetBB = null;
                            for (BasicBlock suc : currentBB.sucesores) {
                                if (suc != targetSalto) {
                                    targetBB = suc;
                                    break;
                                }
                            }

                        }
                        saltoRealizado = true;

                    } catch (Exception e) {

                        return null;
                    }
                    break;

                case "return":

                    return o1;

                case "=":

                    if (esVariable(ins.operando1) && !esReferencia(ins.operando1)) {
                        if (o2 == null) {

                            return null;
                        }
                        mem.put(ins.operando1, o2);

                    } else {

                    }
                    break;

                case "PRINT":
                case "READ":
                case "malloc":
                case "CALL":

                    return null;

                default:
                    String result = calcular(ins.operador, o1, o2);
                    if (result == null) {

                        return null;
                    }
                    if (ins.indiceOriginal != -1) {
                        res.put(ins.indiceOriginal, result);

                    } else {

                    }
                    break;
            }

            if (saltoRealizado) {
                currentBB = targetBB;
                ip = 0;
                if (currentBB == null) {

                    break;
                }
            } else {
                ip++;
            }
        }

        if (stepCount >= STEP_LIMIT) {

        } else {

        }

        return null;
    }

    private boolean eliminarIfsConFuncionesInvalidas(List<BasicBlock> bloques, Map<String, BasicBlock> mapaEtiquetas) {

        boolean cambios = false;
        for (BasicBlock bb : bloques) {
            if (bb.eliminada || !bb.esAlcanzable || bb.instrucciones.isEmpty())
                continue;

            Instruccion instr = bb.getUltimaInstruccion();

            if (instr != null && !instr.eliminada && instr.operador != null && instr.operador.startsWith("if")) {
                String cond = instr.operando1;

                if (!esValor(cond) && !esVariable(cond) && !esReferenciaSimple(cond)) {

                    if (getFuncionByName(cond) == null) {

                        instr.eliminada = true;
                        cambios = true;

                        BasicBlock target = mapaEtiquetas.get(instr.operando2);

                        if (target != null) {
                            bb.sucesores.remove(target);
                            target.predecesores.remove(bb);
                        }

                    }
                }
            }
        }
        return cambios;
    }

    private boolean eliminarIfsConFuncionesInvalidasGlobal() {
        boolean c = false;
        for (Funcion f : mapaFunciones.values()) {
            if (mapaFunciones.containsValue(f)) {

                c |= eliminarIfsConFuncionesInvalidas(f.bloques, f.mapaEtiquetas);
            }
        }

        c |= eliminarIfsConFuncionesInvalidas(bloquesMain, mapaEtiquetasMain);

        return c;
    }

    private Map<String, String> simularValoresBloque(BasicBlock bb) {
        Map<String, String> mem = new HashMap<>();
        Map<Integer, String> res = new HashMap<>();

        Function<String, String> resolver = o -> {
            if (o == null || o.isEmpty() || "-".equals(o))
                return o;
            if (esValor(o))
                return o;
            if (esReferenciaSimple(o))
                try {
                    return res.get(Integer.parseInt(o.replaceAll("[()* ]", "")));
                } catch (Exception e) {
                    return null;
                }
            return mem.get(o);
        };

        for (Instruccion instr : bb.instrucciones) {
            if (instr.eliminada || instr.esEtiqueta)
                continue;

            String o1 = resolver.apply(instr.operando1);
            String o2 = resolver.apply(instr.operando2);

            if ("=".equals(instr.operador) && esVariable(instr.operando1) && !esReferencia(instr.operando1)) {
                if (o2 != null) {
                    mem.put(instr.operando1, o2);
                } else {
                    mem.remove(instr.operando1);
                }
            } else if (!esInstruccionCritica(instr)) {
                String result = calcular(instr.operador, o1, o2);
                if (result != null && instr.indiceOriginal != -1) {
                    res.put(instr.indiceOriginal, result);
                }
            } else if (instr.operador.startsWith("if") || "goto".equals(instr.operador)
                    || "return".equals(instr.operador)) {
                break;
            }
        }
        return mem;
    }

    private String calcular(String op, String v1, String v2) {
        if (v1 == null || (needsTwoOperands(op) && v2 == null))
            return null;
        String v2s = (v2 == null || v2.isEmpty() || "-".equals(v2)) ? "0" : v2;
        try {
            if ("&&".equals(op))
                return Boolean.toString(parseBool(v1) && parseBool(v2));
            if ("||".equals(op))
                return Boolean.toString(parseBool(v1) || parseBool(v2));
            if ("!".equals(op))
                return Boolean.toString(!parseBool(v1));
        } catch (Exception e) {
        }
        try {
            double d1 = Double.parseDouble(v1), d2 = Double.parseDouble(v2);
            switch (op) {
                case ">":
                    return Boolean.toString(d1 > d2);
                case "<":
                    return Boolean.toString(d1 < d2);
                case ">=":
                    return Boolean.toString(d1 >= d2);
                case "<=":
                    return Boolean.toString(d1 <= d2);
                case "==":
                    return Boolean.toString(d1 == d2);
                case "!=":
                    return Boolean.toString(d1 != d2);
            }
        } catch (Exception e) {
            String s1 = v1.replaceAll("^[\"']|[\"']$", ""), s2 = v2 != null ? v2.replaceAll("^[\"']|[\"']$", "") : null;
            if ("==".equals(op))
                return Boolean.toString(s1.equals(s2));
            if ("!=".equals(op))
                return Boolean.toString(!s1.equals(s2));
        }
        try {

            String v2s_safe = (v2 == null || v2.isEmpty() || "-".equals(v2)) ? "0" : v2;

            boolean esInt = v1 != null && v2s_safe != null &&
                    !v1.contains(".") && !v1.contains("e") && !v1.contains("E") &&
                    !v2s_safe.contains(".") && !v2s_safe.contains("e") && !v2s_safe.contains("E");

            double dv1 = Double.parseDouble(v1);
            Double res = null;
            switch (op) {
                case "+":
                    res = dv1 + Double.parseDouble(v2s_safe);
                    break;
                case "-":
                    res = dv1 - Double.parseDouble(v2s_safe);
                    break;
                case "*":
                    res = dv1 * Double.parseDouble(v2s_safe);
                    break;
                case "/":
                    double div = Double.parseDouble(v2s_safe);
                    if (div == 0)
                        return null;

                    if (esInt) {

                        res = (double) (Long.parseLong(v1) / Long.parseLong(v2s_safe));
                    } else {

                        res = dv1 / div;
                    }

                    break;
                case "neg":
                    res = -dv1;
                    break;
            }
            if (res != null) {

                if (esInt && res % 1 == 0) {
                    return String.valueOf(res.longValue());
                }

                if (res % 1 == 0) {
                    String intVal = String.valueOf(res.longValue());
                    if (!esInt)
                        return intVal + ".0";
                    return intVal;
                }

                return res.toString();

            }
        } catch (Exception e) {
        }
        if ("CONCAT".equals(op)) {
            String s1 = (v1.startsWith("\"") && v1.endsWith("\"")) || (v1.startsWith("'") && v1.endsWith("'"))
                    ? v1.substring(1, Math.max(1, v1.length() - 1))
                    : v1;
            String s2 = (v2.startsWith("\"") && v2.endsWith("\"")) || (v2.startsWith("'") && v2.endsWith("'"))
                    ? v2.substring(1, Math.max(1, v2.length() - 1))
                    : v2;
            return "\"" + s1 + s2 + "\"";
        }
        return null;
    }

    private boolean needsTwoOperands(String op) {
        if (op == null)
            return false;
        return "+-*/><=&|!".contains(op) && op.length() == 1 && !"!".equals(op) || "CONCAT".equals(op)
                || op.matches("[<>!=]=") || op.matches("&&") || op.matches("\\|\\|");
    }

    private Object getDefinicion(Instruccion i) {
        if (i == null || i.operador == null || i.esEtiqueta || i.eliminada) {
            return null;
        }

        if ("=".equals(i.operador) && esVariable(i.operando1)) {
            if (esVariable(i.operando1) && !esReferencia(i.operando1)) {
                return i.operando1;
            }
            return null;
        }
        if ("param_load".equals(i.operador)) {
            return i.operando1;
        }
        if ("malloc".equals(i.operador)) {
            return i.operando1;
        }
        if ("READ".equals(i.operador) && esVariable(i.operando1)) {
            if (esVariable(i.operando1) && !esReferencia(i.operando1)) {
                return i.operando1;
            }
            return null;
        }

        if ("CALL".equals(i.operador)) {
            Funcion f = getFuncionByName(i.operando1);
            boolean puedeRetornar = true;
            if (f != null && f.bloques != null) {
                boolean tieneReturn = f.bloques.stream()
                        .filter(bb -> bb.esAlcanzable && !bb.eliminada)
                        .flatMap(bb -> bb.instrucciones.stream())
                        .anyMatch(instr -> !instr.eliminada && "return".equals(instr.operador));
                if (!tieneReturn) {
                    puedeRetornar = false;
                }
            } else if (f == null) {
                puedeRetornar = true;
            }

            if (puedeRetornar && i.indiceOriginal != -1) {
                return i.indiceOriginal;
            } else {
                return null;
            }
        }

        if (esInstruccionCriticaParaDefinicion(i)) {
            return null;
        }

        if (i.indiceOriginal != -1) {
            return i.indiceOriginal;
        }

        return null;
    }

    private boolean esInstruccionCriticaParaDefinicion(Instruccion i) {
        if (i == null || i.operador == null)
            return true;
        return i.operador.equals("PRINT") || i.operador.equals("READ") || i.operador.equals("return")
                || i.operador.contains("if") || i.operador.equals("goto") || i.operador.equals("param")
                || i.operador.equals("malloc")
                || ("=".equals(i.operador) && esReferencia(i.operando1))
                || "CHECK_BOUNDS".equals(i.operador);
    }

    private void addUso(List<Object> u, String op) {
        if (op == null || "-".equals(op))
            return;
        if (esVariable(op)) {
            u.add(op);
        } else if (esReferenciaSimple(op)) {
            try {
                u.add(Integer.parseInt(op.replaceAll("[()* ]", "")));
            } catch (Exception e) {
            }
        }

        if (op.startsWith("*(") || esReferencia(op)) {
            extraerUsosDeReferenciaMem(op, u);
        }
    }

    private List<Object> getUsos(Instruccion i) {
        List<Object> u = new ArrayList<>();

        if (i.operando1 != null) {
            if ("=".equals(i.operador) || "param_load".equals(i.operador) || "malloc".equals(i.operador)
                    || "READ".equals(i.operador)) {

                if ("=".equals(i.operador) && esReferencia(i.operando1)) {
                    addUso(u, i.operando1);
                }
                if ("READ".equals(i.operador) && esReferencia(i.operando1)) {
                    addUso(u, i.operando1);
                }
            } else {

                addUso(u, i.operando1);
            }
        }

        if (i.operando2 != null) {
            addUso(u, i.operando2);
        }

        return u;
    }

    private void extraerUsosDeReferenciaMem(String r, List<Object> u) {
        String c = r.substring(r.startsWith("*") ? 2 : 1, r.length() - 1).trim();
        int p = c.indexOf('+');
        String b = (p == -1) ? c : c.substring(0, p).trim();
        String o = (p == -1) ? null : c.substring(p + 1).trim();
        if (esVariable(b))
            u.add(b);
        else if (esReferenciaSimple(b))
            try {
                u.add(Integer.parseInt(b.replaceAll("[()* ]", "")));
            } catch (Exception e) {
            }
        if (o != null) {
            if (esVariable(o))
                u.add(o);
            else if (esReferenciaSimple(o))
                try {
                    u.add(Integer.parseInt(o.replaceAll("[()* ]", "")));
                } catch (Exception e) {
                }
        }
    }

    private boolean esReferenciaAIndiceEliminado(String op, Set<Integer> elim) {
        if (esReferenciaSimple(op))
            try {
                return elim.contains(Integer.parseInt(op.replaceAll("[()* ]", "")));
            } catch (Exception e) {
                return false;
            }
        return false;
    }

    private boolean esReferenciaA(String op, int idx) {
        if (esReferenciaSimple(op))
            try {
                return Integer.parseInt(op.replaceAll("[()* ]", "")) == idx;
            } catch (Exception e) {
                return false;
            }
        return false;
    }

    private boolean esDefinicionDe(Instruccion i, String v) {
        if (i.eliminada)
            return false;
        if ("param_load".equals(i.operador) && v.equals(i.operando1))
            return true;
        if ("malloc".equals(i.operador) && v.equals(i.operando1))
            return true;
        return "=".equals(i.operador) && v.equals(i.operando1);
    }

    private boolean esInstruccionCritica(Instruccion i) {
        if (i == null || i.operador == null)
            return true;

        if ("CALL".equals(i.operador)) {
            Funcion f = getFuncionByName(i.operando1);
            if (f == null)
                return true;
            return f.tieneEfectosSecundarios;
        }

        return i.operador.equals("PRINT")
                || i.operador.equals("PRINTLN")
                || i.operador.equals("READ")
                || i.operador.equals("return")
                || i.operador.contains("if")
                || i.operador.equals("goto")
                || i.operador.equals("param")

                || i.operador.equals("malloc")
                || ("=".equals(i.operador) && esReferencia(i.operando1))
                || "CHECK_BOUNDS".equals(i.operador);
    }

    private boolean esVariable(String s) {
        return s != null && (s.startsWith("$") || s.startsWith("#") || s.startsWith("@") || s.matches("t\\d+"));
    }

    private boolean esReferencia(String s) {
        return s != null
                && (s.matches("\\*?\\( *(@\\w+|t\\d+|\\d+) *\\)")
                        || (s.contains("+") && (s.startsWith("@") || s.startsWith("*("))));
    }

    private boolean esReferenciaSimple(String s) {
        return s != null && s.matches("\\*?\\( *\\d+ *\\)");
    }

    private boolean esNumerico(String s) {
        return s != null && s.matches("-?\\d+(\\.\\d+)?([eE][-+]?\\d+)?");
    }

    private boolean esValor(String s) {
        return s != null && (esNumerico(s) || (s.startsWith("\"") && s.endsWith("\""))
                || (s.startsWith("'") && s.endsWith("'")) || "true".equalsIgnoreCase(s) || "false".equalsIgnoreCase(s));
    }

    private Funcion getFuncionByName(String n) {
        if (n == null)
            return null;

        String canonicalName = n.startsWith("_") ? n.substring(1) : n;
        Funcion func = mapaFunciones.get(canonicalName);

        if (func != null && !func.nombre.equals(n) && !n.startsWith("_")) {

        }
        return func;

    }

    private void limpiezaFinalExtrema() {

        boolean cambios;
        int pass = 0;
        do {
            pass++;

            cambios = false;

            boolean c1 = eliminarFuncionesNoUsadas();
            if (c1) {

                cambios = true;
            }

            boolean cIf = eliminarIfsConFuncionesInvalidasGlobal();
            if (cIf)
                cambios = true;

            boolean cP = eliminarParamsHuerfanosGlobal();
            if (cP) {

                cambios = true;
            }
            boolean c2 = eliminarReferenciasAIndicesEliminados();
            if (c2) {

                cambios = true;
            }
            boolean c4 = eliminarBloquesInaccesibles(bloquesMain);
            for (Funcion f : mapaFunciones.values())
                if (mapaFunciones.containsValue(f))
                    c4 |= eliminarBloquesInaccesibles(f.bloques);
            if (c4) {

                cambios = true;
            }

            runLivenessAnalysis(bloquesMain);
            for (Funcion f : mapaFunciones.values()) {
                if (mapaFunciones.containsValue(f)) {
                    runLivenessAnalysis(f.bloques);
                }
            }

            boolean c3 = eliminarCodigoMuerto(bloquesMain);
            for (Funcion f : mapaFunciones.values()) {
                if (mapaFunciones.containsValue(f))
                    c3 |= eliminarCodigoMuerto(f.bloques);
            }
            if (c3) {

                cambios = true;
            }

            cambios = c1 || cIf || c2 || c3 || c4 || cP;

        } while (cambios && pass < 10);

        eliminarSaltosAETiquetasInexistentesGlobal();

        eliminarEtiquetasNoUsadasGlobal();

    }

    private void eliminarSaltosAETiquetasInexistentesGlobal() {
        for (Funcion f : mapaFunciones.values())
            eliminarSaltosAETiquetasInexistentes(f.bloques);
        eliminarSaltosAETiquetasInexistentes(bloquesMain);
    }

    private boolean eliminarSaltosAETiquetasInexistentes(List<BasicBlock> bloques) {
        boolean c = false;
        Set<String> defs = new HashSet<>();
        for (BasicBlock bb : bloques) {
            Instruccion prim = bb.getPrimeraInstruccion();
            if (prim != null && prim.esEtiqueta)
                defs.add(prim.etiquetaNombre);
        }
        for (BasicBlock bb : bloques) {
            Instruccion i = bb.getUltimaInstruccion();
            if (i == null || i.eliminada)
                continue;
            String t = null;
            if ("goto".equals(i.operador))
                t = i.operando1;
            else if (i.operador != null && i.operador.startsWith("if"))
                t = i.operando2;
            if (t != null && !defs.contains(t)) {
                if (!i.eliminada) {

                    i.eliminada = true;
                    c = true;
                }
            }
        }
        return c;
    }

    private void eliminarEtiquetasNoUsadasGlobal() {
        for (Funcion f : mapaFunciones.values())
            eliminarEtiquetasNoUsadas(f.bloques);
        eliminarEtiquetasNoUsadas(bloquesMain);
    }

    private boolean eliminarEtiquetasNoUsadas(List<BasicBlock> bloques) {
        boolean c = false;
        Set<String> usos = new HashSet<>();
        for (BasicBlock bb : bloques)
            for (Instruccion i : bb.instrucciones)
                if (!i.eliminada) {
                    if ("goto".equals(i.operador))
                        usos.add(i.operando1);
                    else if (i.operador != null && i.operador.startsWith("if"))
                        usos.add(i.operando2);
                }
        for (BasicBlock bb : bloques)
            for (Instruccion i : bb.instrucciones)
                if (!i.eliminada && i.esEtiqueta && !usos.contains(i.etiquetaNombre)) {
                    i.eliminada = true;
                    c = true;
                }
        return c;
    }

    private void escribirArchivoOptimizado() {

        try (PrintWriter pw = new PrintWriter(this.archivoSalida)) {
            pw.println("begin:");
            Map<Integer, Integer> mapaIdxGlobal = new HashMap<>();
            int indiceGlobalActual = 0;

            List<Instruccion> instruccionesFinalesGlobales = new ArrayList<>();

            List<String> nombresFuncionesOrdenados = new ArrayList<>(mapaFunciones.keySet());
            Collections.sort(nombresFuncionesOrdenados);

            for (String nombreFunc : nombresFuncionesOrdenados) {
                Funcion f = mapaFunciones.get(nombreFunc);

                if (mapaFunciones.containsKey(nombreFunc)) {
                    instruccionesFinalesGlobales.add(new Instruccion(-1, "FUNC_START", nombreFunc, null));

                    boolean funcTieneInstrucciones = false;
                    for (BasicBlock bb : f.bloques) {
                        if (bb.esAlcanzable && !bb.eliminada) {
                            for (Instruccion i : bb.instrucciones) {
                                if (!i.eliminada) {
                                    instruccionesFinalesGlobales.add(i);
                                    funcTieneInstrucciones = true;
                                }
                            }
                        }
                    }
                    if (funcTieneInstrucciones) {
                        instruccionesFinalesGlobales.add(new Instruccion(-1, "FUNC_END", nombreFunc, null));
                    } else {

                        instruccionesFinalesGlobales.remove(instruccionesFinalesGlobales.size() - 1);

                    }
                }
            }

            for (BasicBlock bb : bloquesMain) {
                if (bb.esAlcanzable && !bb.eliminada) {
                    for (Instruccion i : bb.instrucciones) {
                        if (!i.eliminada) {
                            instruccionesFinalesGlobales.add(i);
                        }
                    }
                }
            }

            for (Instruccion i : instruccionesFinalesGlobales) {
                if (!i.esEtiqueta && i.operador != null && !i.operador.equals("FUNC_START")
                        && !i.operador.equals("FUNC_END")) {
                    if (i.indiceOriginal != -1 && !i.operador.equals("const")) {
                        mapaIdxGlobal.put(i.indiceOriginal, indiceGlobalActual);
                    }
                    indiceGlobalActual++;
                }
            }

            indiceGlobalActual = 0;
            Set<String> etiquetasUsadas = recolectarEtiquetasUsadas(instruccionesFinalesGlobales);

            for (Instruccion i : instruccionesFinalesGlobales) {
                if (i.esEtiqueta) {
                    if (!i.eliminada && etiquetasUsadas.contains(i.etiquetaNombre)) {
                        pw.println(i.etiquetaNombre + ":");
                    }
                } else if (i.operador != null && i.operador.equals("FUNC_START")) {
                    pw.println("FUNC_" + i.operando1 + ":");
                } else if (i.operador != null && i.operador.equals("FUNC_END")) {
                    pw.println("END_FUNC_" + i.operando1 + ":");
                } else if (!i.eliminada && !i.operador.equals("const")) {
                    String op1T = traducirReferencia(i.operando1, mapaIdxGlobal);
                    String op2T = traducirReferencia(i.operando2, mapaIdxGlobal);

                    boolean ref1Invalida = esReferenciaSimple(i.operando1) && op1T == null;
                    boolean ref2Invalida = esReferenciaSimple(i.operando2) && op2T == null;

                    if (ref1Invalida || ref2Invalida) {

                        continue;
                    }

                    pw.println(i.toFinalString(indiceGlobalActual, op1T, op2T));
                    indiceGlobalActual++;
                }
            }

            pw.println("end:");
        } catch (Exception e) {

        }
    }

    private Set<String> recolectarEtiquetasUsadas(List<Instruccion> instrucciones) {
        Set<String> usadas = new HashSet<>();
        for (Instruccion i : instrucciones) {
            if (!i.eliminada && !i.esEtiqueta) {
                if ("goto".equals(i.operador) && i.operando1 != null) {
                    usadas.add(i.operando1);
                } else if (i.operador != null && i.operador.startsWith("if") && i.operando2 != null) {
                    usadas.add(i.operando2);
                }
            }
        }
        return usadas;
    }

    private boolean leerYParsear() {
        mapaEtiquetasMain.clear();
        instruccionesMainPlanas.clear();
        mapaFunciones.clear();
        mapaIndicesOriginales.clear();
        try (BufferedReader br = new BufferedReader(new FileReader(archivoEntrada))) {
            String l;
            Funcion f = null;
            List<Instruccion> currentList = instruccionesMainPlanas;
            while ((l = br.readLine()) != null) {
                l = l.trim();
                if (l.isEmpty() || l.equals("end:") || l.equals("begin:"))
                    continue;
                if (l.startsWith("FUNC_")) {

                    String funcNameRaw = l.substring(5, l.indexOf(':'));
                    String funcNameCanonical = funcNameRaw.startsWith("_") ? funcNameRaw.substring(1) : funcNameRaw;

                    f = mapaFunciones.computeIfAbsent(funcNameCanonical, k -> new Funcion(k, this.mapaFunciones));

                    currentList = f.instruccionesPlanas;

                    continue;
                }
                if (l.startsWith("END_FUNC")) {

                    f = null;

                    currentList = instruccionesMainPlanas;
                    continue;
                }
                Instruccion i = parsearLinea(l);
                if (i != null) {

                    if (currentList != null) {
                        currentList.add(i);
                        if (i.indiceOriginal != -1)
                            mapaIndicesOriginales.put(i.indiceOriginal, i);
                    } else {

                    }

                }
            }
        } catch (Exception e) {

            return false;
        }

        mapaFunciones.values().forEach(Funcion::analizar);
        return true;
    }

    private Instruccion parsearLinea(String l) {
        if (l.matches("L\\d+:"))
            return new Instruccion(l.substring(0, l.length() - 1));

        Matcher m = Pattern.compile("^\\((\\d+)\\)\\s*(.*)").matcher(l);
        if (!m.matches())
            return null;

        try {
            int idx = Integer.parseInt(m.group(1));
            String cont = m.group(2).trim();

            int c1 = cont.indexOf(',');

            if (c1 == -1) {
                boolean inQuote = false;
                for (int i = 0; i < cont.length(); i++) {
                    if (cont.charAt(i) == '"')
                        inQuote = !inQuote;
                    if (cont.charAt(i) == ' ' && !inQuote) {
                        c1 = i;
                        break;
                    }
                }
            }

            if (c1 == -1) {

                return new Instruccion(idx, cont, null, null);
            }

            String op = cont.substring(0, c1).trim();
            String r = cont.substring(c1 + 1).trim();

            int c2 = -1;
            boolean inQuote = false;
            for (int i = 0; i < r.length(); i++) {
                if (r.charAt(i) == '"')
                    inQuote = !inQuote;
                if (r.charAt(i) == ',' && !inQuote) {
                    c2 = i;
                    break;
                }
            }

            if (c2 != -1) {
                String o1 = r.substring(0, c2).trim();
                String o2 = r.substring(c2 + 1).trim();
                return new Instruccion(idx, op, o1, o2);
            } else {
                String o1 = r;
                return new Instruccion(idx, op, o1, null);
            }
        } catch (Exception e) {

            return null;
        }
    }

    private String traducirReferencia(String o, Map<Integer, Integer> m) {
        if (o == null)
            return null;
        if (esReferenciaSimple(o)) {
            try {
                boolean p = o.startsWith("*");
                int idx = Integer.parseInt(o.replaceAll("[()* ]", ""));
                if (!m.containsKey(idx))
                    return null;
                int nIdx = m.get(idx);
                return p ? "*(" + nIdx + ")" : "(" + nIdx + ")";
            } catch (Exception e) {
            }
        }
        return o;
    }

    private double parseDoubleSeguro(String s) {
        if (s == null)
            return Double.NaN;
        try {

            if ("true".equalsIgnoreCase(s))
                return 1.0;
            if ("false".equalsIgnoreCase(s))
                return 0.0;
            return Double.parseDouble(s);
        } catch (NumberFormatException e) {
            return Double.NaN;
        }
    }

    private boolean esValorNumericoOBooleano(String s) {
        return s != null && (esNumerico(s) || "true".equalsIgnoreCase(s) || "false".equalsIgnoreCase(s));
    }

    private void propagarValor(List<Instruccion> instrucciones, int indiceOriginal, String valorNuevo) {
        if (indiceOriginal == -1 || valorNuevo == null)
            return;

        boolean foundOriginal = false;

        for (Instruccion instr : instrucciones) {

            if (!foundOriginal && instr.indiceOriginal == indiceOriginal) {
                foundOriginal = true;
                continue;
            }

            if (foundOriginal && !instr.eliminada) {

                instr.operando1 = reemplazarReferenciaEnOperando(instr.operando1, indiceOriginal, valorNuevo);
                instr.operando2 = reemplazarReferenciaEnOperando(instr.operando2, indiceOriginal, valorNuevo);

            }
        }
    }

    private boolean eliminarSubexpresionesComunesBloque(List<Instruccion> instrucciones) {
        boolean cambios = false;

        Map<String, Integer> expresionesDisponibles = new HashMap<>();

        Map<Integer, String> valoresConstantesConocidos = new HashMap<>();

        Map<String, Set<String>> varUsadaEnExpresion = new HashMap<>();

        for (int i = 0; i < instrucciones.size(); i++) {
            Instruccion instr = instrucciones.get(i);
            if (instr.eliminada || instr.esEtiqueta || instr.operador == null) {
                continue;
            }

            String op1Resuelto = instr.operando1;
            if (esReferenciaSimple(op1Resuelto)) {
                try {
                    int idx = Integer.parseInt(op1Resuelto.replaceAll("[()* ]", ""));
                    if (valoresConstantesConocidos.containsKey(idx)) {
                        op1Resuelto = valoresConstantesConocidos.get(idx);
                    }
                } catch (Exception e) {
                }
            }
            String op2Resuelto = instr.operando2;
            if (esReferenciaSimple(op2Resuelto)) {
                try {
                    int idx = Integer.parseInt(op2Resuelto.replaceAll("[()* ]", ""));
                    if (valoresConstantesConocidos.containsKey(idx)) {
                        op2Resuelto = valoresConstantesConocidos.get(idx);
                    }
                } catch (Exception e) {
                }
            }

            Object def = getDefinicion(instr);
            if (def instanceof String) {
                String definedVar = (String) def;

                if (varUsadaEnExpresion.containsKey(definedVar)) {
                    for (String exprKeyAInvalidar : varUsadaEnExpresion.get(definedVar)) {
                        expresionesDisponibles.remove(exprKeyAInvalidar);
                    }

                    varUsadaEnExpresion.remove(definedVar);
                }
            }

            if (esOperacionCalculable(instr.operador) && instr.indiceOriginal != -1) {

                String op1Key = op1Resuelto != null ? op1Resuelto : "-";
                String op2Key = op2Resuelto != null ? op2Resuelto : "-";
                String exprKey;

                if (("+".equals(instr.operador) || "*".equals(instr.operador)) && op1Key.compareTo(op2Key) > 0) {

                    exprKey = instr.operador + "," + op2Key + "," + op1Key;
                } else {
                    exprKey = instr.operador + "," + op1Key + "," + op2Key;
                }

                if (expresionesDisponibles.containsKey(exprKey)) {

                    int indiceExistente = expresionesDisponibles.get(exprKey);
                    String valorExistenteRef = "(" + indiceExistente + ")";

                    if (!instr.eliminada) {
                        instr.eliminada = true;
                        cambios = true;

                        propagarValorDesde(instrucciones, i + 1, instr.indiceOriginal, valorExistenteRef);

                        valoresConstantesConocidos.put(instr.indiceOriginal, valorExistenteRef);

                    }

                } else {

                    if (!esInstruccionCritica(instr)) {
                        expresionesDisponibles.put(exprKey, instr.indiceOriginal);

                        registrarUsoVariableCSE(varUsadaEnExpresion, instr.operando1, exprKey);
                        registrarUsoVariableCSE(varUsadaEnExpresion, instr.operando2, exprKey);

                        if (valoresConstantesConocidos.containsKey(instr.indiceOriginal)) {

                        } else {

                            String resCalculado = calcular(instr.operador, op1Resuelto, op2Resuelto);
                            if (resCalculado != null) {
                                valoresConstantesConocidos.put(instr.indiceOriginal, resCalculado);
                            }
                        }
                    }
                }
            } else if ("const".equals(instr.operador) || ("noop".equals(instr.operador) && instr.eliminada)) {

                if (instr.indiceOriginal != -1 && instr.operando1 != null) {
                    valoresConstantesConocidos.put(instr.indiceOriginal, instr.operando1);
                }
            } else if ("=".equals(instr.operador) && esVariable(instr.operando1) && !esReferencia(instr.operando1)) {

                if (op2Resuelto != null) {

                }
            }
        }
        return cambios;
    }

    private boolean esOperacionCalculable(String operador) {
        if (operador == null)
            return false;

        Set<String> calculables = new HashSet<>(Arrays.asList(
                "+", "-", "*", "/", "neg",
                "==", "!=", "<", ">", "<=", ">=",
                "&&", "||", "!",
                "CONCAT"));
        return calculables.contains(operador);
    }

    private void registrarUsoVariableCSE(Map<String, Set<String>> varUsadaEnExpresion, String operandoOriginal,
            String exprKey) {
        if (operandoOriginal == null || "-".equals(operandoOriginal))
            return;

        if (esVariable(operandoOriginal)) {
            varUsadaEnExpresion.computeIfAbsent(operandoOriginal, k -> new HashSet<>()).add(exprKey);
        } else if (esReferenciaSimple(operandoOriginal)) {

        }

    }

    private void propagarValorDesde(List<Instruccion> instrucciones, int startIndex, int indiceOriginal,
            String valorNuevo) {
        if (indiceOriginal == -1 || valorNuevo == null)
            return;

        for (int i = startIndex; i < instrucciones.size(); i++) {
            Instruccion instr = instrucciones.get(i);
            if (!instr.eliminada) {

                instr.operando1 = reemplazarReferenciaEnOperando(instr.operando1, indiceOriginal, valorNuevo);
                instr.operando2 = reemplazarReferenciaEnOperando(instr.operando2, indiceOriginal, valorNuevo);

            }
        }
    }

    private String reemplazarReferenciaEnOperando(String operando, int indiceAReemplazar, String valorNuevo) {
        if (operando == null) {
            return null;
        }

        String refDirecta = "(" + indiceAReemplazar + ")";
        String refIndirecta = "*(" + indiceAReemplazar + ")";

        if (operando.equals(refDirecta)) {
            return valorNuevo;
        }

        if (operando.equals(refIndirecta)) {

            if (valorNuevo.startsWith("(") && valorNuevo.endsWith(")")) {
                return "*" + valorNuevo;
            }

            if (esNumerico(valorNuevo)) {
                return "*(" + valorNuevo + ")";
            }

            if (esVariable(valorNuevo)) {
                return "*(" + valorNuevo + ")";
            }
        }

        return operando;
    }
}