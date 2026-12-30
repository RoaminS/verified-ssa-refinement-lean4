// Copyright 2026 Romain Kocupyr. SPDX-License-Identifier: Apache-2.0
//! Reference Rust RegVM for the 16-register fragment of Alive2 3-valued semantics (Value | Poison | UB).

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SVal {
    Val(u32),
    Poison,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Ok(SVal),
    Ub,
}

/// Alive2 refinement relation: `src ⊑ tgt`.
pub fn refines(src: Outcome, tgt: Outcome) -> bool {
    match (src, tgt) {
        (Outcome::Ub, _) => true,
        (Outcome::Ok(SVal::Poison), Outcome::Ok(_)) => true,
        (Outcome::Ok(SVal::Val(v1)), Outcome::Ok(SVal::Val(v2))) => v1 == v2,
        _ => false,
    }
}

use Outcome::{Ok as Done, Ub};
use SVal::{Poison, Val};

fn execute(regs: &mut [SVal; 16], code: &[[u32; 5]], ret: usize) -> Outcome {
    for &[op, dst, a, b, imm] in code {
        let x = regs[a as usize];
        let y = regs[b as usize];
        regs[dst as usize] = match (op, x, y) {
            (0, _, _) => Val(imm),
            (6, v, _) => v,
            (5, _, Poison | Val(0)) => return Ub,
            (_, Poison, _) | (_, _, Poison) => Poison,
            (1, Val(l), Val(r)) => Val(l.wrapping_add(r)),
            (2, Val(l), Val(r)) => Val(l ^ r),
            (3, Val(l), Val(r)) => Val(l & r),
            (4, Val(l), Val(r)) => l.checked_shl(r).map_or(Poison, Val),
            (5, Val(l), Val(r)) => Val(l / r),
            (7, Val(l), Val(r)) => Val(l.wrapping_mul(r)),
            _ => panic!("invalid opcode"),
        };
    }
    Done(regs[ret])
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("--batch") {
        for line in std::io::stdin().lines() {
            let line = line.unwrap();
            let mut fields = line.split_whitespace().map(|s| s.parse::<u32>().unwrap());
            let n = fields.next().unwrap();
            let ret = fields.next().unwrap();
            assert!(n <= 64 && ret < 16);
            let mut regs = std::array::from_fn(|_| {
                let tag = fields.next().unwrap();
                let v = fields.next().unwrap();
                match tag {
                    0 => Val(v),
                    1 => Poison,
                    _ => panic!("invalid tag"),
                }
            });
            let code: Vec<[u32; 5]> = (0..n)
                .map(|_| std::array::from_fn(|_| fields.next().unwrap()))
                .collect();
            assert!(fields.next().is_none());
            match execute(&mut regs, &code, ret as usize) {
                Done(Val(v)) => println!("0 {v}"),
                Done(Poison) => println!("1 0"),
                Ub => println!("2 0"),
            }
        }
        return;
    }
    let mut regs = [Val(0); 16];
    regs[0] = Val(0x7fff_ffff);
    let src = execute(&mut regs, &[[0, 1, 0, 0, 1], [1, 2, 0, 1, 0]], 2);
    assert_eq!(src, Done(Val(0x8000_0000)));
    assert!(!refines(src, Done(Val(0))));
    assert!(refines(Done(Poison), Done(Val(0))));
    assert!(refines(Ub, Done(Val(1))));
    assert!(!refines(Done(Val(0)), Ub));
    assert!(!refines(Done(Poison), Ub));
    assert!(!refines(Done(Val(0)), Done(Poison)));
    println!("VC04_RUST_REGVM_PASS");
}
