import java.io.BufferedReader;
import java.io.FileReader;

public class TestParser {

    public static void main(String[] args) {
        if (args.length == 0) {
            System.out.println("ERROR: Debes proporcionar el nombre del archivo .ci a probar.");
            System.out.println("Ejemplo de uso: java TestParser hello.ci");
            return;
        }

        String archivoCI = args[0];
        System.out.println("--- INICIANDO PRUEBA DE DIAGNÓSTICO DEL PARSER (VERSIÓN CORREGIDA) ---");
        System.out.println("--- Leyendo archivo: " + archivoCI + " ---");

        try (BufferedReader br = new BufferedReader(new FileReader(archivoCI))) {
            String linea;
            int numeroDeLinea = 0;
            
            while ((linea = br.readLine()) != null) {
                linea = linea.trim();
                if (linea.isEmpty() || linea.startsWith("begin") || linea.startsWith("end")) {
                    continue;
                }
                
                numeroDeLinea++;
                System.out.println("\n[Línea #" + numeroDeLinea + " Original]: " + linea);

                try {
                    int finIndice = linea.indexOf(')');
                    if (finIndice == -1) {
                        System.out.println("  -> ERROR: La línea no tiene un formato (indice) válido.");
                        continue;
                    }
                    String contenido = linea.substring(finIndice + 1).trim();

                    String op, op1, op2;

                    // ======================================================================
                    // === LÓGICA DE PARSEO CORREGIDA Y DEFINITIVA ==========================
                    // ======================================================================
                    // Esta lógica primero separa el operador del resto de la cadena.
                    String[] partesPrincipales = contenido.split(",", 2);
                    String primerElemento = partesPrincipales[0].trim();
                    String resto = (partesPrincipales.length > 1) ? partesPrincipales[1].trim() : "";

                    if (primerElemento.equals("=")) {
                        op = "=";
                        // Ahora, el 'resto' contiene "$a, 5". Lo separamos.
                        String[] operandos = resto.split(",", 2);
                        op1 = (operandos.length > 0) ? operandos[0].trim() : "[DESTINO VACÍO]";
                        op2 = (operandos.length > 1) ? operandos[1].trim() : "[FUENTE VACÍA]";
                    } else {
                        op = primerElemento;
                        // El 'resto' contiene "2, 3". Lo separamos.
                        String[] operandos = resto.split(",", 2);
                        op1 = (operandos.length > 0) ? operandos[0].trim() : "[OPERANDO1 VACÍO]";
                        op2 = (operandos.length > 1) ? operandos[1].trim() : "[OPERANDO2 VACÍO]";
                    }
                    // ======================================================================

                    System.out.println("  -> [Parseado]  op: '" + op + "', op1: '" + op1 + "', op2: '" + op2 + "'");

                } catch (Exception parseException) {
                    System.out.println("  -> Ocurrió una excepción al parsear esta línea: " + parseException.getMessage());
                }
            }
        } catch (Exception fileException) {
            System.err.println("ERROR FATAL: No se pudo leer el archivo: " + fileException.getMessage());
        }
        
        System.out.println("\n--- FIN DE LA PRUEBA ---");
    }
}