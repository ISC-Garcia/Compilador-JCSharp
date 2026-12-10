#include <iostream>

int main() {
    std::cout << "--- Tablas de Multiplicar (con FOR) ---\n";

    for (int i = 1; i <= 10; i++) {
        std::cout << "--- Tabla del " << i << " ---\n";
        
        for (int j = 1; j <= 10; j++) {
            int resultado = i * j;
            std::cout << i << " x " << j << " = " << resultado << "\n";
        }
        
        std::cout << "\n";
    }
    
    std::cout << "--- Fin del programa FOR ---\n";
    
    return 0;
}
