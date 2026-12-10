# JCSharp

Compilador académico de escritorio para el lenguaje JCSharp. Se hizo en equipo para estudiar las fases de compilación: análisis léxico, sintáctico y semántico, generación y optimización de código intermedio, y traducción a ensamblador x86-64 para Windows.

## Carpetas

- [Compilador/](Compilador/) contiene el proyecto de NetBeans con Ant.
- [Compilador/src/compilador/](Compilador/src/compilador/) contiene la gramática de JavaCC, el parser, el optimizador, el generador de ensamblador y los programas de prueba en JCSharp.
- [docs/](docs/) contiene los manuales [técnico](docs/Manual_Tecnico_JCSharp_FInal.pdf) y [de usuario](docs/Manual_Usuario_JCSharp_Final.pdf).
- [ejemplos/comparaciones/](ejemplos/comparaciones/) contiene las versiones en C++ y Python del ejercicio de tablas de multiplicar.
- [herramientas/](herramientas/) contiene el archivo de JavaCC usado en el proyecto. La distribución de NASM está en [Compilador/nasm-3.01rc2/](Compilador/nasm-3.01rc2/).

## Compilar y probar en Windows

Usa JDK 23 y abre la carpeta `Compilador` en NetBeans. Puedes pasar el archivo `.jcs` como argumento al ejecutar `JCSharp`. Para compilar el mismo proyecto desde PowerShell con un ejemplo corto:

```powershell
Set-Location -LiteralPath '.\Compilador\src\compilador'
$classes = Join-Path $env:TEMP ('jcsharp-' + [guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $classes | Out-Null
$sources = Get-ChildItem -Filter '*.java' | Select-Object -ExpandProperty FullName
javac -encoding UTF-8 -d $classes $sources
if ($LASTEXITCODE -eq 0) { java -cp $classes JCSharp HolaMundo2.jcs }
```

Para generar y ejecutar el `.exe`, el compilador llama a `nasm` y a `gcc` de MinGW-w64. Ambos deben estar en el PATH. Los archivos `.ci`, `.cio`, `.asm`, `.obj` y `.exe` se generan junto al programa `.jcs`. Ejecuta ejemplos de confianza, porque el compilador inicia el ejecutable al terminar de enlazarlo.

El proyecto incluye el parser generado. JavaCC hace falta si vas a regenerarlo a partir de `JCSharp.jj`.
