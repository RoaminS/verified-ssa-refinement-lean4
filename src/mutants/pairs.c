/* Emit both sides of each miscompilation as executable RegVM programs. */
#include <stdio.h>
int main(void) {
    /* Return register, then opcode/dst/a/b/imm tuples. */
    puts("2  0 1 0 0 1  1 2 0 1 0");
    puts("2  0 2 0 0 0");
    puts("2  0 2 0 0 0");
    puts("2  5 3 0 1 0  0 2 0 0 0");
    puts("2  0 1 0 0 32  4 2 0 1 0");
    puts("3  0 1 0 0 32  4 2 0 1 0  5 3 0 2 0");
    puts("2  0 1 0 0 0  7 2 0 1 0");
    puts("2  0 1 0 0 32  4 2 0 1 0");
    return 0;
}
