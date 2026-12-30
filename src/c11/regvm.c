/* Copyright 2026 Romain Kocupyr. SPDX-License-Identifier: Apache-2.0 */
/* Reference executable RegVM (C11) for the 16-register fragment. */
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

typedef enum {
    OP_CONST = 0,
    OP_ADD   = 1,
    OP_XOR   = 2,
    OP_AND   = 3,
    OP_SHL   = 4,
    OP_UDIV  = 5,
    OP_MOV   = 6,
    OP_MUL   = 7
} reg_op_t;

typedef struct {
    reg_op_t op;
    uint8_t dst;
    uint8_t r1;
    uint8_t r2;
    uint32_t imm;
} reg_instr_t;

typedef enum {
    VM_OK = 0,
    VM_POISON = 1,
    VM_UB = 2
} vm_status_t;

typedef struct {
    uint32_t val;
    bool poison;
} sval_t;

static vm_status_t run_regvm(const reg_instr_t *prog, size_t n, sval_t regs[16],
                             uint8_t ret_reg, sval_t *out) {
    for (size_t i = 0; i < n; ++i) {
        reg_instr_t ins = prog[i];
        if (ins.dst >= 16 || ins.r1 >= 16 || ins.r2 >= 16) return VM_UB;
        sval_t a = regs[ins.r1];
        sval_t b = regs[ins.r2];
        switch (ins.op) {
            case OP_CONST:
                regs[ins.dst] = (sval_t){ins.imm, false};
                break;
            case OP_MOV:
                regs[ins.dst] = a;
                break;
            case OP_ADD:
                regs[ins.dst] = (a.poison || b.poison)
                    ? (sval_t){0, true}
                    : (sval_t){a.val + b.val, false};
                break;
            case OP_XOR:
                regs[ins.dst] = (a.poison || b.poison)
                    ? (sval_t){0, true}
                    : (sval_t){a.val ^ b.val, false};
                break;
            case OP_AND:
                regs[ins.dst] = (a.poison || b.poison)
                    ? (sval_t){0, true}
                    : (sval_t){a.val & b.val, false};
                break;
            case OP_MUL:
                regs[ins.dst] = (a.poison || b.poison)
                    ? (sval_t){0, true}
                    : (sval_t){(uint32_t)((uint64_t)a.val * b.val), false};
                break;
            case OP_SHL:
                if (a.poison || b.poison || b.val >= 32U) {
                    regs[ins.dst] = (sval_t){0, true};
                } else {
                    regs[ins.dst] = (sval_t){a.val << b.val, false};
                }
                break;
            case OP_UDIV:
                if (b.poison || b.val == 0U) return VM_UB;
                regs[ins.dst] = a.poison
                    ? (sval_t){0, true}
                    : (sval_t){a.val / b.val, false};
                break;
        }
    }
    if (ret_reg >= 16) return VM_UB;
    *out = regs[ret_reg];
    return out->poison ? VM_POISON : VM_OK;
}

#ifndef REGVM_LIBRARY
int main(void) {
    /* Exercise both same-register rewrites on concrete input. */
    sval_t regs1[16] = {{0, false}};
    sval_t regs2[16] = {{0, false}};
    regs1[0] = (sval_t){0x12345678U, false};
    regs2[0] = regs1[0];

    const reg_instr_t src_prog[2] = {
        {OP_XOR, 1, 0, 0, 0},
        {OP_AND, 2, 1, 1, 0},
    };
    const reg_instr_t opt_prog[2] = {
        {OP_CONST, 1, 0, 0, 0},
        {OP_MOV,   2, 1, 0, 0},
    };
    sval_t o1 = {0, false}, o2 = {0, false};
    assert(run_regvm(src_prog, 2, regs1, 2, &o1) == VM_OK);
    assert(run_regvm(opt_prog, 2, regs2, 2, &o2) == VM_OK);
    assert(o1.val == o2.val && !o1.poison && !o2.poison && o1.val == 0U);

    /* Verify shift >= 32 produces poison (NOT C UB!) and udiv by 0 produces explicit VM_UB */
    sval_t regs3[16] = {{0, false}};
    regs3[0] = (sval_t){7U, false};
    regs3[1] = (sval_t){32U, false};
    const reg_instr_t shl_prog[1] = {{OP_SHL, 2, 0, 1, 0}};
    sval_t o3 = {0, false};
    assert(run_regvm(shl_prog, 1, regs3, 2, &o3) == VM_POISON);

    sval_t regs4[16] = {{0, false}};
    regs4[0] = (sval_t){7U, false};
    regs4[1] = (sval_t){0U, false};
    const reg_instr_t div_prog[1] = {{OP_UDIV, 2, 0, 1, 0}};
    sval_t o4 = {0, false};
    assert(run_regvm(div_prog, 1, regs4, 2, &o4) == VM_UB);

    printf("VC04_C11_REGVM_PASS\n");
    return 0;
}

#endif
