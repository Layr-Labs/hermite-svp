import Submission.Code

/-! Decoded RV64IM instruction lemmas [2500..2999]. -/
namespace HermiteSVP.Gen
open Riscv RiscvZkvm.Rv64

theorem dec_2500 : (image.code[2500]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 2500 (by unfold codeLen; omega)]; rfl
theorem dec_2501 : (image.code[2501]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2501 (by unfold codeLen; omega)]; rfl
theorem dec_2502 : (image.code[2502]?).bind decodeInstruction = some (.base (.JAL .x1 (2087540 : BitVec 21))) := by rw [root_getElem?_eq 2502 (by unfold codeLen; omega)]; rfl
theorem dec_2503 : (image.code[2503]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 2503 (by unfold codeLen; omega)]; rfl
theorem dec_2504 : (image.code[2504]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 2504 (by unfold codeLen; omega)]; rfl
theorem dec_2505 : (image.code[2505]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (40 : BitVec 12))) := by rw [root_getElem?_eq 2505 (by unfold codeLen; omega)]; rfl
theorem dec_2506 : (image.code[2506]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (72 : BitVec 12))) := by rw [root_getElem?_eq 2506 (by unfold codeLen; omega)]; rfl
theorem dec_2507 : (image.code[2507]?).bind decodeInstruction = some (.base (.LD .x11 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 2507 (by unfold codeLen; omega)]; rfl
theorem dec_2508 : (image.code[2508]?).bind decodeInstruction = some (.base (.LD .x12 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 2508 (by unfold codeLen; omega)]; rfl
theorem dec_2509 : (image.code[2509]?).bind decodeInstruction = some (.base (.SLLI .x12 .x12 (1 : BitVec 6))) := by rw [root_getElem?_eq 2509 (by unfold codeLen; omega)]; rfl
theorem dec_2510 : (image.code[2510]?).bind decodeInstruction = some (.base (.JAL .x1 (2087508 : BitVec 21))) := by rw [root_getElem?_eq 2510 (by unfold codeLen; omega)]; rfl
theorem dec_2511 : (image.code[2511]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 2511 (by unfold codeLen; omega)]; rfl
theorem dec_2512 : (image.code[2512]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 2512 (by unfold codeLen; omega)]; rfl
theorem dec_2513 : (image.code[2513]?).bind decodeInstruction = some (.base (.SLLI .x7 .x6 (4 : BitVec 6))) := by rw [root_getElem?_eq 2513 (by unfold codeLen; omega)]; rfl
theorem dec_2514 : (image.code[2514]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 2514 (by unfold codeLen; omega)]; rfl
theorem dec_2515 : (image.code[2515]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by rw [root_getElem?_eq 2515 (by unfold codeLen; omega)]; rfl
theorem dec_2516 : (image.code[2516]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 2516 (by unfold codeLen; omega)]; rfl
theorem dec_2517 : (image.code[2517]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (20 : BitVec 12))) := by rw [root_getElem?_eq 2517 (by unfold codeLen; omega)]; rfl
theorem dec_2518 : (image.code[2518]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 2518 (by unfold codeLen; omega)]; rfl
theorem dec_2519 : (image.code[2519]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 2519 (by unfold codeLen; omega)]; rfl
theorem dec_2520 : (image.code[2520]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 2520 (by unfold codeLen; omega)]; rfl
theorem dec_2521 : (image.code[2521]?).bind decodeInstruction = some (.base (.JAL .x1 (2087600 : BitVec 21))) := by rw [root_getElem?_eq 2521 (by unfold codeLen; omega)]; rfl
theorem dec_2522 : (image.code[2522]?).bind decodeInstruction = some (.base (.JAL .x0 (2096472 : BitVec 21))) := by rw [root_getElem?_eq 2522 (by unfold codeLen; omega)]; rfl
theorem dec_2523 : (image.code[2523]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 2523 (by unfold codeLen; omega)]; rfl
theorem dec_2524 : (image.code[2524]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 2524 (by unfold codeLen; omega)]; rfl
theorem dec_2525 : (image.code[2525]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 2525 (by unfold codeLen; omega)]; rfl
theorem dec_2526 : (image.code[2526]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (1 : BitVec 12))) := by rw [root_getElem?_eq 2526 (by unfold codeLen; omega)]; rfl
theorem dec_2527 : (image.code[2527]?).bind decodeInstruction = some (.base (.BGE .x6 .x7 (12 : BitVec 13))) := by rw [root_getElem?_eq 2527 (by unfold codeLen; omega)]; rfl
theorem dec_2528 : (image.code[2528]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (24 : BitVec 12))) := by rw [root_getElem?_eq 2528 (by unfold codeLen; omega)]; rfl
theorem dec_2529 : (image.code[2529]?).bind decodeInstruction = some (.base (.JAL .x0 (2097080 : BitVec 21))) := by rw [root_getElem?_eq 2529 (by unfold codeLen; omega)]; rfl
theorem dec_2530 : (image.code[2530]?).bind decodeInstruction = some (.base (.LD .x1 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 2530 (by unfold codeLen; omega)]; rfl
theorem dec_2531 : (image.code[2531]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2531 (by unfold codeLen; omega)]; rfl
theorem dec_2532 : (image.code[2532]?).bind decodeInstruction = some (.base (.JAL .x3 (2094652 : BitVec 21))) := by rw [root_getElem?_eq 2532 (by unfold codeLen; omega)]; rfl
theorem dec_2533 : (image.code[2533]?).bind decodeInstruction = some (.base (.SD .x5 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2533 (by unfold codeLen; omega)]; rfl
theorem dec_2534 : (image.code[2534]?).bind decodeInstruction = some (.base (.SD .x5 .x10 (24 : BitVec 12))) := by rw [root_getElem?_eq 2534 (by unfold codeLen; omega)]; rfl
theorem dec_2535 : (image.code[2535]?).bind decodeInstruction = some (.base (.SD .x5 .x11 (32 : BitVec 12))) := by rw [root_getElem?_eq 2535 (by unfold codeLen; omega)]; rfl
theorem dec_2536 : (image.code[2536]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 2536 (by unfold codeLen; omega)]; rfl
theorem dec_2537 : (image.code[2537]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (104 : BitVec 12))) := by rw [root_getElem?_eq 2537 (by unfold codeLen; omega)]; rfl
theorem dec_2538 : (image.code[2538]?).bind decodeInstruction = some (.base (.LD .x11 .x6 (72 : BitVec 12))) := by rw [root_getElem?_eq 2538 (by unfold codeLen; omega)]; rfl
theorem dec_2539 : (image.code[2539]?).bind decodeInstruction = some (.base (.LD .x12 .x5 (32 : BitVec 12))) := by rw [root_getElem?_eq 2539 (by unfold codeLen; omega)]; rfl
theorem dec_2540 : (image.code[2540]?).bind decodeInstruction = some (.base (.SLLI .x12 .x12 (1 : BitVec 6))) := by rw [root_getElem?_eq 2540 (by unfold codeLen; omega)]; rfl
theorem dec_2541 : (image.code[2541]?).bind decodeInstruction = some (.base (.JAL .x1 (2087384 : BitVec 21))) := by rw [root_getElem?_eq 2541 (by unfold codeLen; omega)]; rfl
theorem dec_2542 : (image.code[2542]?).bind decodeInstruction = some (.base (.JAL .x3 (2094612 : BitVec 21))) := by rw [root_getElem?_eq 2542 (by unfold codeLen; omega)]; rfl
theorem dec_2543 : (image.code[2543]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (32 : BitVec 12))) := by rw [root_getElem?_eq 2543 (by unfold codeLen; omega)]; rfl
theorem dec_2544 : (image.code[2544]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2544 (by unfold codeLen; omega)]; rfl
theorem dec_2545 : (image.code[2545]?).bind decodeInstruction = some (.base (.SD .x5 .x28 (40 : BitVec 12))) := by rw [root_getElem?_eq 2545 (by unfold codeLen; omega)]; rfl
theorem dec_2546 : (image.code[2546]?).bind decodeInstruction = some (.base (.JAL .x3 (2094596 : BitVec 21))) := by rw [root_getElem?_eq 2546 (by unfold codeLen; omega)]; rfl
theorem dec_2547 : (image.code[2547]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2547 (by unfold codeLen; omega)]; rfl
theorem dec_2548 : (image.code[2548]?).bind decodeInstruction = some (.base (.BGE .x0 .x28 (452 : BitVec 13))) := by rw [root_getElem?_eq 2548 (by unfold codeLen; omega)]; rfl
theorem dec_2549 : (image.code[2549]?).bind decodeInstruction = some (.base (.JAL .x3 (2094584 : BitVec 21))) := by rw [root_getElem?_eq 2549 (by unfold codeLen; omega)]; rfl
theorem dec_2550 : (image.code[2550]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2550 (by unfold codeLen; omega)]; rfl
theorem dec_2551 : (image.code[2551]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 2551 (by unfold codeLen; omega)]; rfl
theorem dec_2552 : (image.code[2552]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (4 : BitVec 6))) := by rw [root_getElem?_eq 2552 (by unfold codeLen; omega)]; rfl
theorem dec_2553 : (image.code[2553]?).bind decodeInstruction = some (.base (.ADD .x30 .x7 .x29)) := by rw [root_getElem?_eq 2553 (by unfold codeLen; omega)]; rfl
theorem dec_2554 : (image.code[2554]?).bind decodeInstruction = some (.base (.LD .x14 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 2554 (by unfold codeLen; omega)]; rfl
theorem dec_2555 : (image.code[2555]?).bind decodeInstruction = some (.base (.LD .x15 .x30 (8 : BitVec 12))) := by rw [root_getElem?_eq 2555 (by unfold codeLen; omega)]; rfl
theorem dec_2556 : (image.code[2556]?).bind decodeInstruction = some (.base (.OR .x16 .x14 .x15)) := by rw [root_getElem?_eq 2556 (by unfold codeLen; omega)]; rfl
theorem dec_2557 : (image.code[2557]?).bind decodeInstruction = some (.base (.BEQ .x16 .x0 (400 : BitVec 13))) := by rw [root_getElem?_eq 2557 (by unfold codeLen; omega)]; rfl
theorem dec_2558 : (image.code[2558]?).bind decodeInstruction = some (.base (.LD .x16 .x30 (4080 : BitVec 12))) := by rw [root_getElem?_eq 2558 (by unfold codeLen; omega)]; rfl
theorem dec_2559 : (image.code[2559]?).bind decodeInstruction = some (.base (.LD .x17 .x30 (4088 : BitVec 12))) := by rw [root_getElem?_eq 2559 (by unfold codeLen; omega)]; rfl
theorem dec_2560 : (image.code[2560]?).bind decodeInstruction = some (.base (.OR .x12 .x16 .x17)) := by rw [root_getElem?_eq 2560 (by unfold codeLen; omega)]; rfl
theorem dec_2561 : (image.code[2561]?).bind decodeInstruction = some (.base (.BEQ .x12 .x0 (312 : BitVec 13))) := by rw [root_getElem?_eq 2561 (by unfold codeLen; omega)]; rfl
theorem dec_2562 : (image.code[2562]?).bind decodeInstruction = some (.base (.SD .x5 .x15 (48 : BitVec 12))) := by rw [root_getElem?_eq 2562 (by unfold codeLen; omega)]; rfl
theorem dec_2563 : (image.code[2563]?).bind decodeInstruction = some (.base (.XOR .x12 .x15 .x17)) := by rw [root_getElem?_eq 2563 (by unfold codeLen; omega)]; rfl
theorem dec_2564 : (image.code[2564]?).bind decodeInstruction = some (.base (.SD .x5 .x12 (56 : BitVec 12))) := by rw [root_getElem?_eq 2564 (by unfold codeLen; omega)]; rfl
theorem dec_2565 : (image.code[2565]?).bind decodeInstruction = some (.base (.BGE .x15 .x0 (20 : BitVec 13))) := by rw [root_getElem?_eq 2565 (by unfold codeLen; omega)]; rfl
theorem dec_2566 : (image.code[2566]?).bind decodeInstruction = some (.base (.SUB .x14 .x0 .x14)) := by rw [root_getElem?_eq 2566 (by unfold codeLen; omega)]; rfl
theorem dec_2567 : (image.code[2567]?).bind decodeInstruction = some (.base (.SUB .x15 .x0 .x15)) := by rw [root_getElem?_eq 2567 (by unfold codeLen; omega)]; rfl
theorem dec_2568 : (image.code[2568]?).bind decodeInstruction = some (.base (.BEQ .x14 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 2568 (by unfold codeLen; omega)]; rfl
theorem dec_2569 : (image.code[2569]?).bind decodeInstruction = some (.base (.ADDI .x15 .x15 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2569 (by unfold codeLen; omega)]; rfl
theorem dec_2570 : (image.code[2570]?).bind decodeInstruction = some (.base (.SD .x22 .x14 (0 : BitVec 12))) := by rw [root_getElem?_eq 2570 (by unfold codeLen; omega)]; rfl
theorem dec_2571 : (image.code[2571]?).bind decodeInstruction = some (.base (.SD .x22 .x15 (8 : BitVec 12))) := by rw [root_getElem?_eq 2571 (by unfold codeLen; omega)]; rfl
theorem dec_2572 : (image.code[2572]?).bind decodeInstruction = some (.base (.BGE .x17 .x0 (20 : BitVec 13))) := by rw [root_getElem?_eq 2572 (by unfold codeLen; omega)]; rfl
theorem dec_2573 : (image.code[2573]?).bind decodeInstruction = some (.base (.SUB .x16 .x0 .x16)) := by rw [root_getElem?_eq 2573 (by unfold codeLen; omega)]; rfl
theorem dec_2574 : (image.code[2574]?).bind decodeInstruction = some (.base (.SUB .x17 .x0 .x17)) := by rw [root_getElem?_eq 2574 (by unfold codeLen; omega)]; rfl
theorem dec_2575 : (image.code[2575]?).bind decodeInstruction = some (.base (.BEQ .x16 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 2575 (by unfold codeLen; omega)]; rfl
theorem dec_2576 : (image.code[2576]?).bind decodeInstruction = some (.base (.ADDI .x17 .x17 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2576 (by unfold codeLen; omega)]; rfl
theorem dec_2577 : (image.code[2577]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 2577 (by unfold codeLen; omega)]; rfl
theorem dec_2578 : (image.code[2578]?).bind decodeInstruction = some (.base (.MUL .x13 .x13 .x18)) := by rw [root_getElem?_eq 2578 (by unfold codeLen; omega)]; rfl
theorem dec_2579 : (image.code[2579]?).bind decodeInstruction = some (.base (.ADD .x13 .x22 .x13)) := by rw [root_getElem?_eq 2579 (by unfold codeLen; omega)]; rfl
theorem dec_2580 : (image.code[2580]?).bind decodeInstruction = some (.base (.SD .x13 .x16 (0 : BitVec 12))) := by rw [root_getElem?_eq 2580 (by unfold codeLen; omega)]; rfl
theorem dec_2581 : (image.code[2581]?).bind decodeInstruction = some (.base (.SD .x13 .x17 (8 : BitVec 12))) := by rw [root_getElem?_eq 2581 (by unfold codeLen; omega)]; rfl
theorem dec_2582 : (image.code[2582]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 2582 (by unfold codeLen; omega)]; rfl
theorem dec_2583 : (image.code[2583]?).bind decodeInstruction = some (.base (.ADDI .x11 .x13 (0 : BitVec 12))) := by rw [root_getElem?_eq 2583 (by unfold codeLen; omega)]; rfl
theorem dec_2584 : (image.code[2584]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 2584 (by unfold codeLen; omega)]; rfl
theorem dec_2585 : (image.code[2585]?).bind decodeInstruction = some (.base (.JAL .x1 (2087640 : BitVec 21))) := by rw [root_getElem?_eq 2585 (by unfold codeLen; omega)]; rfl
theorem dec_2586 : (image.code[2586]?).bind decodeInstruction = some (.base (.BLT .x10 .x0 (212 : BitVec 13))) := by rw [root_getElem?_eq 2586 (by unfold codeLen; omega)]; rfl
theorem dec_2587 : (image.code[2587]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (13 : BitVec 12))) := by rw [root_getElem?_eq 2587 (by unfold codeLen; omega)]; rfl
theorem dec_2588 : (image.code[2588]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2588 (by unfold codeLen; omega)]; rfl
theorem dec_2589 : (image.code[2589]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2589 (by unfold codeLen; omega)]; rfl
theorem dec_2590 : (image.code[2590]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2590 (by unfold codeLen; omega)]; rfl
theorem dec_2591 : (image.code[2591]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 2591 (by unfold codeLen; omega)]; rfl
theorem dec_2592 : (image.code[2592]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 2592 (by unfold codeLen; omega)]; rfl
theorem dec_2593 : (image.code[2593]?).bind decodeInstruction = some (.base (.ADDI .x12 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 2593 (by unfold codeLen; omega)]; rfl
theorem dec_2594 : (image.code[2594]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 2594 (by unfold codeLen; omega)]; rfl
theorem dec_2595 : (image.code[2595]?).bind decodeInstruction = some (.base (.MUL .x13 .x13 .x18)) := by rw [root_getElem?_eq 2595 (by unfold codeLen; omega)]; rfl
theorem dec_2596 : (image.code[2596]?).bind decodeInstruction = some (.base (.ADD .x13 .x22 .x13)) := by rw [root_getElem?_eq 2596 (by unfold codeLen; omega)]; rfl
theorem dec_2597 : (image.code[2597]?).bind decodeInstruction = some (.base (.ADDI .x14 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 2597 (by unfold codeLen; omega)]; rfl
theorem dec_2598 : (image.code[2598]?).bind decodeInstruction = some (.base (.ADDI .x15 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 2598 (by unfold codeLen; omega)]; rfl
theorem dec_2599 : (image.code[2599]?).bind decodeInstruction = some (.base (.JAL .x1 (2088104 : BitVec 21))) := by rw [root_getElem?_eq 2599 (by unfold codeLen; omega)]; rfl
theorem dec_2600 : (image.code[2600]?).bind decodeInstruction = some (.base (.JAL .x3 (2094380 : BitVec 21))) := by rw [root_getElem?_eq 2600 (by unfold codeLen; omega)]; rfl
theorem dec_2601 : (image.code[2601]?).bind decodeInstruction = some (.base (.LD .x12 .x5 (56 : BitVec 12))) := by rw [root_getElem?_eq 2601 (by unfold codeLen; omega)]; rfl
theorem dec_2602 : (image.code[2602]?).bind decodeInstruction = some (.base (.BGE .x12 .x0 (28 : BitVec 13))) := by rw [root_getElem?_eq 2602 (by unfold codeLen; omega)]; rfl
theorem dec_2603 : (image.code[2603]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (13 : BitVec 12))) := by rw [root_getElem?_eq 2603 (by unfold codeLen; omega)]; rfl
theorem dec_2604 : (image.code[2604]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2604 (by unfold codeLen; omega)]; rfl
theorem dec_2605 : (image.code[2605]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2605 (by unfold codeLen; omega)]; rfl
theorem dec_2606 : (image.code[2606]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 2606 (by unfold codeLen; omega)]; rfl
theorem dec_2607 : (image.code[2607]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 2607 (by unfold codeLen; omega)]; rfl
theorem dec_2608 : (image.code[2608]?).bind decodeInstruction = some (.base (.JAL .x1 (2087196 : BitVec 21))) := by rw [root_getElem?_eq 2608 (by unfold codeLen; omega)]; rfl
theorem dec_2609 : (image.code[2609]?).bind decodeInstruction = some (.base (.JAL .x3 (2094344 : BitVec 21))) := by rw [root_getElem?_eq 2609 (by unfold codeLen; omega)]; rfl
theorem dec_2610 : (image.code[2610]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2610 (by unfold codeLen; omega)]; rfl
theorem dec_2611 : (image.code[2611]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 2611 (by unfold codeLen; omega)]; rfl
theorem dec_2612 : (image.code[2612]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (4 : BitVec 6))) := by rw [root_getElem?_eq 2612 (by unfold codeLen; omega)]; rfl
theorem dec_2613 : (image.code[2613]?).bind decodeInstruction = some (.base (.ADD .x10 .x7 .x29)) := by rw [root_getElem?_eq 2613 (by unfold codeLen; omega)]; rfl
theorem dec_2614 : (image.code[2614]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2614 (by unfold codeLen; omega)]; rfl
theorem dec_2615 : (image.code[2615]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 2615 (by unfold codeLen; omega)]; rfl
theorem dec_2616 : (image.code[2616]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 2616 (by unfold codeLen; omega)]; rfl
theorem dec_2617 : (image.code[2617]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 2617 (by unfold codeLen; omega)]; rfl
theorem dec_2618 : (image.code[2618]?).bind decodeInstruction = some (.base (.JAL .x1 (2087076 : BitVec 21))) := by rw [root_getElem?_eq 2618 (by unfold codeLen; omega)]; rfl
theorem dec_2619 : (image.code[2619]?).bind decodeInstruction = some (.base (.JAL .x3 (2094304 : BitVec 21))) := by rw [root_getElem?_eq 2619 (by unfold codeLen; omega)]; rfl
theorem dec_2620 : (image.code[2620]?).bind decodeInstruction = some (.base (.LD .x12 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 2620 (by unfold codeLen; omega)]; rfl
theorem dec_2621 : (image.code[2621]?).bind decodeInstruction = some (.base (.BGE .x12 .x0 (32 : BitVec 13))) := by rw [root_getElem?_eq 2621 (by unfold codeLen; omega)]; rfl
theorem dec_2622 : (image.code[2622]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2622 (by unfold codeLen; omega)]; rfl
theorem dec_2623 : (image.code[2623]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 2623 (by unfold codeLen; omega)]; rfl
theorem dec_2624 : (image.code[2624]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (4 : BitVec 6))) := by rw [root_getElem?_eq 2624 (by unfold codeLen; omega)]; rfl
theorem dec_2625 : (image.code[2625]?).bind decodeInstruction = some (.base (.ADD .x10 .x7 .x29)) := by rw [root_getElem?_eq 2625 (by unfold codeLen; omega)]; rfl
theorem dec_2626 : (image.code[2626]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 2626 (by unfold codeLen; omega)]; rfl
theorem dec_2627 : (image.code[2627]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 2627 (by unfold codeLen; omega)]; rfl
theorem dec_2628 : (image.code[2628]?).bind decodeInstruction = some (.base (.JAL .x1 (2087116 : BitVec 21))) := by rw [root_getElem?_eq 2628 (by unfold codeLen; omega)]; rfl
theorem dec_2629 : (image.code[2629]?).bind decodeInstruction = some (.base (.JAL .x3 (2094264 : BitVec 21))) := by rw [root_getElem?_eq 2629 (by unfold codeLen; omega)]; rfl
theorem dec_2630 : (image.code[2630]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 2630 (by unfold codeLen; omega)]; rfl
theorem dec_2631 : (image.code[2631]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2631 (by unfold codeLen; omega)]; rfl
theorem dec_2632 : (image.code[2632]?).bind decodeInstruction = some (.base (.ADD .x11 .x6 .x28)) := by rw [root_getElem?_eq 2632 (by unfold codeLen; omega)]; rfl
theorem dec_2633 : (image.code[2633]?).bind decodeInstruction = some (.base (.ADDI .x10 .x11 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2633 (by unfold codeLen; omega)]; rfl
theorem dec_2634 : (image.code[2634]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (13 : BitVec 12))) := by rw [root_getElem?_eq 2634 (by unfold codeLen; omega)]; rfl
theorem dec_2635 : (image.code[2635]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 2635 (by unfold codeLen; omega)]; rfl
theorem dec_2636 : (image.code[2636]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 2636 (by unfold codeLen; omega)]; rfl
theorem dec_2637 : (image.code[2637]?).bind decodeInstruction = some (.base (.JAL .x1 (2094836 : BitVec 21))) := by rw [root_getElem?_eq 2637 (by unfold codeLen; omega)]; rfl
theorem dec_2638 : (image.code[2638]?).bind decodeInstruction = some (.base (.JAL .x0 (2096796 : BitVec 21))) := by rw [root_getElem?_eq 2638 (by unfold codeLen; omega)]; rfl
theorem dec_2639 : (image.code[2639]?).bind decodeInstruction = some (.base (.JAL .x3 (2094224 : BitVec 21))) := by rw [root_getElem?_eq 2639 (by unfold codeLen; omega)]; rfl
theorem dec_2640 : (image.code[2640]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2640 (by unfold codeLen; omega)]; rfl
theorem dec_2641 : (image.code[2641]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 2641 (by unfold codeLen; omega)]; rfl
theorem dec_2642 : (image.code[2642]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (4 : BitVec 6))) := by rw [root_getElem?_eq 2642 (by unfold codeLen; omega)]; rfl
theorem dec_2643 : (image.code[2643]?).bind decodeInstruction = some (.base (.ADD .x30 .x7 .x29)) := by rw [root_getElem?_eq 2643 (by unfold codeLen; omega)]; rfl
theorem dec_2644 : (image.code[2644]?).bind decodeInstruction = some (.base (.LD .x14 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 2644 (by unfold codeLen; omega)]; rfl
theorem dec_2645 : (image.code[2645]?).bind decodeInstruction = some (.base (.LD .x15 .x30 (8 : BitVec 12))) := by rw [root_getElem?_eq 2645 (by unfold codeLen; omega)]; rfl
theorem dec_2646 : (image.code[2646]?).bind decodeInstruction = some (.base (.LD .x16 .x30 (4080 : BitVec 12))) := by rw [root_getElem?_eq 2646 (by unfold codeLen; omega)]; rfl
theorem dec_2647 : (image.code[2647]?).bind decodeInstruction = some (.base (.LD .x17 .x30 (4088 : BitVec 12))) := by rw [root_getElem?_eq 2647 (by unfold codeLen; omega)]; rfl
theorem dec_2648 : (image.code[2648]?).bind decodeInstruction = some (.base (.SD .x30 .x14 (4080 : BitVec 12))) := by rw [root_getElem?_eq 2648 (by unfold codeLen; omega)]; rfl
theorem dec_2649 : (image.code[2649]?).bind decodeInstruction = some (.base (.SD .x30 .x15 (4088 : BitVec 12))) := by rw [root_getElem?_eq 2649 (by unfold codeLen; omega)]; rfl
theorem dec_2650 : (image.code[2650]?).bind decodeInstruction = some (.base (.SD .x30 .x16 (0 : BitVec 12))) := by rw [root_getElem?_eq 2650 (by unfold codeLen; omega)]; rfl
theorem dec_2651 : (image.code[2651]?).bind decodeInstruction = some (.base (.SD .x30 .x17 (8 : BitVec 12))) := by rw [root_getElem?_eq 2651 (by unfold codeLen; omega)]; rfl
theorem dec_2652 : (image.code[2652]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 2652 (by unfold codeLen; omega)]; rfl
theorem dec_2653 : (image.code[2653]?).bind decodeInstruction = some (.base (.ADD .x11 .x6 .x28)) := by rw [root_getElem?_eq 2653 (by unfold codeLen; omega)]; rfl
theorem dec_2654 : (image.code[2654]?).bind decodeInstruction = some (.base (.ADDI .x10 .x11 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2654 (by unfold codeLen; omega)]; rfl
theorem dec_2655 : (image.code[2655]?).bind decodeInstruction = some (.base (.JAL .x1 (2093820 : BitVec 21))) := by rw [root_getElem?_eq 2655 (by unfold codeLen; omega)]; rfl
theorem dec_2656 : (image.code[2656]?).bind decodeInstruction = some (.base (.JAL .x0 (2096724 : BitVec 21))) := by rw [root_getElem?_eq 2656 (by unfold codeLen; omega)]; rfl
theorem dec_2657 : (image.code[2657]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2657 (by unfold codeLen; omega)]; rfl
theorem dec_2658 : (image.code[2658]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2658 (by unfold codeLen; omega)]; rfl
theorem dec_2659 : (image.code[2659]?).bind decodeInstruction = some (.base (.SD .x5 .x28 (40 : BitVec 12))) := by rw [root_getElem?_eq 2659 (by unfold codeLen; omega)]; rfl
theorem dec_2660 : (image.code[2660]?).bind decodeInstruction = some (.base (.JAL .x0 (2096696 : BitVec 21))) := by rw [root_getElem?_eq 2660 (by unfold codeLen; omega)]; rfl
theorem dec_2661 : (image.code[2661]?).bind decodeInstruction = some (.base (.LD .x1 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 2661 (by unfold codeLen; omega)]; rfl
theorem dec_2662 : (image.code[2662]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2662 (by unfold codeLen; omega)]; rfl
theorem dec_2663 : (image.code[2663]?).bind decodeInstruction = some (.base (.JAL .x3 (2094128 : BitVec 21))) := by rw [root_getElem?_eq 2663 (by unfold codeLen; omega)]; rfl
theorem dec_2664 : (image.code[2664]?).bind decodeInstruction = some (.base (.SD .x5 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2664 (by unfold codeLen; omega)]; rfl
theorem dec_2665 : (image.code[2665]?).bind decodeInstruction = some (.base (.SD .x5 .x10 (24 : BitVec 12))) := by rw [root_getElem?_eq 2665 (by unfold codeLen; omega)]; rfl
theorem dec_2666 : (image.code[2666]?).bind decodeInstruction = some (.base (.SD .x5 .x11 (32 : BitVec 12))) := by rw [root_getElem?_eq 2666 (by unfold codeLen; omega)]; rfl
theorem dec_2667 : (image.code[2667]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 2667 (by unfold codeLen; omega)]; rfl
theorem dec_2668 : (image.code[2668]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (40 : BitVec 12))) := by rw [root_getElem?_eq 2668 (by unfold codeLen; omega)]; rfl
theorem dec_2669 : (image.code[2669]?).bind decodeInstruction = some (.base (.JAL .x3 (2094104 : BitVec 21))) := by rw [root_getElem?_eq 2669 (by unfold codeLen; omega)]; rfl
theorem dec_2670 : (image.code[2670]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2670 (by unfold codeLen; omega)]; rfl
theorem dec_2671 : (image.code[2671]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (32 : BitVec 12))) := by rw [root_getElem?_eq 2671 (by unfold codeLen; omega)]; rfl
theorem dec_2672 : (image.code[2672]?).bind decodeInstruction = some (.base (.BGE .x7 .x28 (520 : BitVec 13))) := by rw [root_getElem?_eq 2672 (by unfold codeLen; omega)]; rfl
theorem dec_2673 : (image.code[2673]?).bind decodeInstruction = some (.base (.ADDI .x28 .x7 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2673 (by unfold codeLen; omega)]; rfl
theorem dec_2674 : (image.code[2674]?).bind decodeInstruction = some (.base (.SD .x5 .x28 (48 : BitVec 12))) := by rw [root_getElem?_eq 2674 (by unfold codeLen; omega)]; rfl
theorem dec_2675 : (image.code[2675]?).bind decodeInstruction = some (.base (.JAL .x3 (2094080 : BitVec 21))) := by rw [root_getElem?_eq 2675 (by unfold codeLen; omega)]; rfl
theorem dec_2676 : (image.code[2676]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 2676 (by unfold codeLen; omega)]; rfl
theorem dec_2677 : (image.code[2677]?).bind decodeInstruction = some (.base (.BLT .x28 .x0 (480 : BitVec 13))) := by rw [root_getElem?_eq 2677 (by unfold codeLen; omega)]; rfl
theorem dec_2678 : (image.code[2678]?).bind decodeInstruction = some (.base (.LD .x29 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 2678 (by unfold codeLen; omega)]; rfl
theorem dec_2679 : (image.code[2679]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2679 (by unfold codeLen; omega)]; rfl
theorem dec_2680 : (image.code[2680]?).bind decodeInstruction = some (.base (.ADD .x30 .x29 .x7)) := by rw [root_getElem?_eq 2680 (by unfold codeLen; omega)]; rfl
theorem dec_2681 : (image.code[2681]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x28)) := by rw [root_getElem?_eq 2681 (by unfold codeLen; omega)]; rfl
theorem dec_2682 : (image.code[2682]?).bind decodeInstruction = some (.base (.ADDI .x14 .x30 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2682 (by unfold codeLen; omega)]; rfl
theorem dec_2683 : (image.code[2683]?).bind decodeInstruction = some (.base (.MUL .x14 .x30 .x14)) := by rw [root_getElem?_eq 2683 (by unfold codeLen; omega)]; rfl
theorem dec_2684 : (image.code[2684]?).bind decodeInstruction = some (.base (.SRLI .x14 .x14 (1 : BitVec 6))) := by rw [root_getElem?_eq 2684 (by unfold codeLen; omega)]; rfl
theorem dec_2685 : (image.code[2685]?).bind decodeInstruction = some (.base (.ADD .x14 .x14 .x31)) := by rw [root_getElem?_eq 2685 (by unfold codeLen; omega)]; rfl
theorem dec_2686 : (image.code[2686]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (520 : BitVec 12))) := by rw [root_getElem?_eq 2686 (by unfold codeLen; omega)]; rfl
theorem dec_2687 : (image.code[2687]?).bind decodeInstruction = some (.base (.MUL .x14 .x14 .x11)) := by rw [root_getElem?_eq 2687 (by unfold codeLen; omega)]; rfl
theorem dec_2688 : (image.code[2688]?).bind decodeInstruction = some (.base (.ADD .x11 .x26 .x14)) := by rw [root_getElem?_eq 2688 (by unfold codeLen; omega)]; rfl
theorem dec_2689 : (image.code[2689]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 2689 (by unfold codeLen; omega)]; rfl
theorem dec_2690 : (image.code[2690]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2690 (by unfold codeLen; omega)]; rfl
theorem dec_2691 : (image.code[2691]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2691 (by unfold codeLen; omega)]; rfl
theorem dec_2692 : (image.code[2692]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (65 : BitVec 12))) := by rw [root_getElem?_eq 2692 (by unfold codeLen; omega)]; rfl
theorem dec_2693 : (image.code[2693]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2693 (by unfold codeLen; omega)]; rfl
theorem dec_2694 : (image.code[2694]?).bind decodeInstruction = some (.base (.JAL .x1 (2089468 : BitVec 21))) := by rw [root_getElem?_eq 2694 (by unfold codeLen; omega)]; rfl
theorem dec_2695 : (image.code[2695]?).bind decodeInstruction = some (.base (.JAL .x3 (2094000 : BitVec 21))) := by rw [root_getElem?_eq 2695 (by unfold codeLen; omega)]; rfl
theorem dec_2696 : (image.code[2696]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 2696 (by unfold codeLen; omega)]; rfl
theorem dec_2697 : (image.code[2697]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 2697 (by unfold codeLen; omega)]; rfl
theorem dec_2698 : (image.code[2698]?).bind decodeInstruction = some (.base (.SD .x5 .x28 (56 : BitVec 12))) := by rw [root_getElem?_eq 2698 (by unfold codeLen; omega)]; rfl
theorem dec_2699 : (image.code[2699]?).bind decodeInstruction = some (.base (.JAL .x3 (2093984 : BitVec 21))) := by rw [root_getElem?_eq 2699 (by unfold codeLen; omega)]; rfl
theorem dec_2700 : (image.code[2700]?).bind decodeInstruction = some (.base (.LD .x29 .x5 (56 : BitVec 12))) := by rw [root_getElem?_eq 2700 (by unfold codeLen; omega)]; rfl
theorem dec_2701 : (image.code[2701]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2701 (by unfold codeLen; omega)]; rfl
theorem dec_2702 : (image.code[2702]?).bind decodeInstruction = some (.base (.BGE .x29 .x7 (256 : BitVec 13))) := by rw [root_getElem?_eq 2702 (by unfold codeLen; omega)]; rfl
theorem dec_2703 : (image.code[2703]?).bind decodeInstruction = some (.base (.LD .x30 .x5 (32 : BitVec 12))) := by rw [root_getElem?_eq 2703 (by unfold codeLen; omega)]; rfl
theorem dec_2704 : (image.code[2704]?).bind decodeInstruction = some (.base (.ADDI .x30 .x30 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2704 (by unfold codeLen; omega)]; rfl
theorem dec_2705 : (image.code[2705]?).bind decodeInstruction = some (.base (.SUB .x31 .x30 .x29)) := by rw [root_getElem?_eq 2705 (by unfold codeLen; omega)]; rfl
theorem dec_2706 : (image.code[2706]?).bind decodeInstruction = some (.base (.SUB .x30 .x30 .x7)) := by rw [root_getElem?_eq 2706 (by unfold codeLen; omega)]; rfl
theorem dec_2707 : (image.code[2707]?).bind decodeInstruction = some (.base (.LD .x15 .x5 (88 : BitVec 12))) := by rw [root_getElem?_eq 2707 (by unfold codeLen; omega)]; rfl
theorem dec_2708 : (image.code[2708]?).bind decodeInstruction = some (.base (.ADDI .x14 .x31 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2708 (by unfold codeLen; omega)]; rfl
theorem dec_2709 : (image.code[2709]?).bind decodeInstruction = some (.base (.MUL .x14 .x31 .x14)) := by rw [root_getElem?_eq 2709 (by unfold codeLen; omega)]; rfl
theorem dec_2710 : (image.code[2710]?).bind decodeInstruction = some (.base (.SRLI .x14 .x14 (1 : BitVec 6))) := by rw [root_getElem?_eq 2710 (by unfold codeLen; omega)]; rfl
theorem dec_2711 : (image.code[2711]?).bind decodeInstruction = some (.base (.ADD .x14 .x14 .x30)) := by rw [root_getElem?_eq 2711 (by unfold codeLen; omega)]; rfl
theorem dec_2712 : (image.code[2712]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (520 : BitVec 12))) := by rw [root_getElem?_eq 2712 (by unfold codeLen; omega)]; rfl
theorem dec_2713 : (image.code[2713]?).bind decodeInstruction = some (.base (.MUL .x14 .x14 .x11)) := by rw [root_getElem?_eq 2713 (by unfold codeLen; omega)]; rfl
theorem dec_2714 : (image.code[2714]?).bind decodeInstruction = some (.base (.ADD .x11 .x15 .x14)) := by rw [root_getElem?_eq 2714 (by unfold codeLen; omega)]; rfl
theorem dec_2715 : (image.code[2715]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (13 : BitVec 12))) := by rw [root_getElem?_eq 2715 (by unfold codeLen; omega)]; rfl
theorem dec_2716 : (image.code[2716]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2716 (by unfold codeLen; omega)]; rfl
theorem dec_2717 : (image.code[2717]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2717 (by unfold codeLen; omega)]; rfl
theorem dec_2718 : (image.code[2718]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (65 : BitVec 12))) := by rw [root_getElem?_eq 2718 (by unfold codeLen; omega)]; rfl
theorem dec_2719 : (image.code[2719]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2719 (by unfold codeLen; omega)]; rfl
theorem dec_2720 : (image.code[2720]?).bind decodeInstruction = some (.base (.JAL .x1 (2089364 : BitVec 21))) := by rw [root_getElem?_eq 2720 (by unfold codeLen; omega)]; rfl
theorem dec_2721 : (image.code[2721]?).bind decodeInstruction = some (.base (.JAL .x3 (2093896 : BitVec 21))) := by rw [root_getElem?_eq 2721 (by unfold codeLen; omega)]; rfl
theorem dec_2722 : (image.code[2722]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 2722 (by unfold codeLen; omega)]; rfl
theorem dec_2723 : (image.code[2723]?).bind decodeInstruction = some (.base (.LD .x29 .x5 (56 : BitVec 12))) := by rw [root_getElem?_eq 2723 (by unfold codeLen; omega)]; rfl
theorem dec_2724 : (image.code[2724]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 2724 (by unfold codeLen; omega)]; rfl
theorem dec_2725 : (image.code[2725]?).bind decodeInstruction = some (.base (.ADD .x30 .x7 .x29)) := by rw [root_getElem?_eq 2725 (by unfold codeLen; omega)]; rfl
theorem dec_2726 : (image.code[2726]?).bind decodeInstruction = some (.base (.ADD .x31 .x7 .x28)) := by rw [root_getElem?_eq 2726 (by unfold codeLen; omega)]; rfl
theorem dec_2727 : (image.code[2727]?).bind decodeInstruction = some (.base (.ADDI .x14 .x30 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2727 (by unfold codeLen; omega)]; rfl
theorem dec_2728 : (image.code[2728]?).bind decodeInstruction = some (.base (.MUL .x14 .x30 .x14)) := by rw [root_getElem?_eq 2728 (by unfold codeLen; omega)]; rfl
theorem dec_2729 : (image.code[2729]?).bind decodeInstruction = some (.base (.SRLI .x14 .x14 (1 : BitVec 6))) := by rw [root_getElem?_eq 2729 (by unfold codeLen; omega)]; rfl
theorem dec_2730 : (image.code[2730]?).bind decodeInstruction = some (.base (.ADD .x14 .x14 .x31)) := by rw [root_getElem?_eq 2730 (by unfold codeLen; omega)]; rfl
theorem dec_2731 : (image.code[2731]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (520 : BitVec 12))) := by rw [root_getElem?_eq 2731 (by unfold codeLen; omega)]; rfl
theorem dec_2732 : (image.code[2732]?).bind decodeInstruction = some (.base (.MUL .x14 .x14 .x11)) := by rw [root_getElem?_eq 2732 (by unfold codeLen; omega)]; rfl
theorem dec_2733 : (image.code[2733]?).bind decodeInstruction = some (.base (.ADD .x11 .x26 .x14)) := by rw [root_getElem?_eq 2733 (by unfold codeLen; omega)]; rfl
theorem dec_2734 : (image.code[2734]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2734 (by unfold codeLen; omega)]; rfl
theorem dec_2735 : (image.code[2735]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2735 (by unfold codeLen; omega)]; rfl
theorem dec_2736 : (image.code[2736]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2736 (by unfold codeLen; omega)]; rfl
theorem dec_2737 : (image.code[2737]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (65 : BitVec 12))) := by rw [root_getElem?_eq 2737 (by unfold codeLen; omega)]; rfl
theorem dec_2738 : (image.code[2738]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2738 (by unfold codeLen; omega)]; rfl
theorem dec_2739 : (image.code[2739]?).bind decodeInstruction = some (.base (.JAL .x1 (2089288 : BitVec 21))) := by rw [root_getElem?_eq 2739 (by unfold codeLen; omega)]; rfl
theorem dec_2740 : (image.code[2740]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 2740 (by unfold codeLen; omega)]; rfl
theorem dec_2741 : (image.code[2741]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2741 (by unfold codeLen; omega)]; rfl
theorem dec_2742 : (image.code[2742]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2742 (by unfold codeLen; omega)]; rfl
theorem dec_2743 : (image.code[2743]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (13 : BitVec 12))) := by rw [root_getElem?_eq 2743 (by unfold codeLen; omega)]; rfl
theorem dec_2744 : (image.code[2744]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 2744 (by unfold codeLen; omega)]; rfl
theorem dec_2745 : (image.code[2745]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 2745 (by unfold codeLen; omega)]; rfl
theorem dec_2746 : (image.code[2746]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2746 (by unfold codeLen; omega)]; rfl
theorem dec_2747 : (image.code[2747]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 2747 (by unfold codeLen; omega)]; rfl
theorem dec_2748 : (image.code[2748]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 2748 (by unfold codeLen; omega)]; rfl
theorem dec_2749 : (image.code[2749]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2749 (by unfold codeLen; omega)]; rfl
theorem dec_2750 : (image.code[2750]?).bind decodeInstruction = some (.base (.JAL .x1 (2087228 : BitVec 21))) := by rw [root_getElem?_eq 2750 (by unfold codeLen; omega)]; rfl
theorem dec_2751 : (image.code[2751]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 2751 (by unfold codeLen; omega)]; rfl
theorem dec_2752 : (image.code[2752]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 2752 (by unfold codeLen; omega)]; rfl
theorem dec_2753 : (image.code[2753]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 2753 (by unfold codeLen; omega)]; rfl
theorem dec_2754 : (image.code[2754]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (512 : BitVec 12))) := by rw [root_getElem?_eq 2754 (by unfold codeLen; omega)]; rfl
theorem dec_2755 : (image.code[2755]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 2755 (by unfold codeLen; omega)]; rfl
theorem dec_2756 : (image.code[2756]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2756 (by unfold codeLen; omega)]; rfl
theorem dec_2757 : (image.code[2757]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2757 (by unfold codeLen; omega)]; rfl
theorem dec_2758 : (image.code[2758]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 2758 (by unfold codeLen; omega)]; rfl
theorem dec_2759 : (image.code[2759]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2759 (by unfold codeLen; omega)]; rfl
theorem dec_2760 : (image.code[2760]?).bind decodeInstruction = some (.base (.JAL .x1 (2086644 : BitVec 21))) := by rw [root_getElem?_eq 2760 (by unfold codeLen; omega)]; rfl
theorem dec_2761 : (image.code[2761]?).bind decodeInstruction = some (.base (.JAL .x3 (2093736 : BitVec 21))) := by rw [root_getElem?_eq 2761 (by unfold codeLen; omega)]; rfl
theorem dec_2762 : (image.code[2762]?).bind decodeInstruction = some (.base (.LD .x29 .x5 (56 : BitVec 12))) := by rw [root_getElem?_eq 2762 (by unfold codeLen; omega)]; rfl
theorem dec_2763 : (image.code[2763]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (1 : BitVec 12))) := by rw [root_getElem?_eq 2763 (by unfold codeLen; omega)]; rfl
theorem dec_2764 : (image.code[2764]?).bind decodeInstruction = some (.base (.SD .x5 .x29 (56 : BitVec 12))) := by rw [root_getElem?_eq 2764 (by unfold codeLen; omega)]; rfl
theorem dec_2765 : (image.code[2765]?).bind decodeInstruction = some (.base (.JAL .x0 (2096888 : BitVec 21))) := by rw [root_getElem?_eq 2765 (by unfold codeLen; omega)]; rfl
theorem dec_2766 : (image.code[2766]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 2766 (by unfold codeLen; omega)]; rfl
theorem dec_2767 : (image.code[2767]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2767 (by unfold codeLen; omega)]; rfl
theorem dec_2768 : (image.code[2768]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2768 (by unfold codeLen; omega)]; rfl
theorem dec_2769 : (image.code[2769]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 2769 (by unfold codeLen; omega)]; rfl
theorem dec_2770 : (image.code[2770]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2770 (by unfold codeLen; omega)]; rfl
theorem dec_2771 : (image.code[2771]?).bind decodeInstruction = some (.base (.JAL .x1 (2086544 : BitVec 21))) := by rw [root_getElem?_eq 2771 (by unfold codeLen; omega)]; rfl
theorem dec_2772 : (image.code[2772]?).bind decodeInstruction = some (.base (.JAL .x3 (2093692 : BitVec 21))) := by rw [root_getElem?_eq 2772 (by unfold codeLen; omega)]; rfl
theorem dec_2773 : (image.code[2773]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2773 (by unfold codeLen; omega)]; rfl
theorem dec_2774 : (image.code[2774]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 2774 (by unfold codeLen; omega)]; rfl
theorem dec_2775 : (image.code[2775]?).bind decodeInstruction = some (.base (.LD .x30 .x5 (32 : BitVec 12))) := by rw [root_getElem?_eq 2775 (by unfold codeLen; omega)]; rfl
theorem dec_2776 : (image.code[2776]?).bind decodeInstruction = some (.base (.ADDI .x30 .x30 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2776 (by unfold codeLen; omega)]; rfl
theorem dec_2777 : (image.code[2777]?).bind decodeInstruction = some (.base (.SUB .x31 .x30 .x28)) := by rw [root_getElem?_eq 2777 (by unfold codeLen; omega)]; rfl
theorem dec_2778 : (image.code[2778]?).bind decodeInstruction = some (.base (.SUB .x30 .x30 .x7)) := by rw [root_getElem?_eq 2778 (by unfold codeLen; omega)]; rfl
theorem dec_2779 : (image.code[2779]?).bind decodeInstruction = some (.base (.LD .x15 .x5 (88 : BitVec 12))) := by rw [root_getElem?_eq 2779 (by unfold codeLen; omega)]; rfl
theorem dec_2780 : (image.code[2780]?).bind decodeInstruction = some (.base (.ADDI .x14 .x31 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2780 (by unfold codeLen; omega)]; rfl
theorem dec_2781 : (image.code[2781]?).bind decodeInstruction = some (.base (.MUL .x14 .x31 .x14)) := by rw [root_getElem?_eq 2781 (by unfold codeLen; omega)]; rfl
theorem dec_2782 : (image.code[2782]?).bind decodeInstruction = some (.base (.SRLI .x14 .x14 (1 : BitVec 6))) := by rw [root_getElem?_eq 2782 (by unfold codeLen; omega)]; rfl
theorem dec_2783 : (image.code[2783]?).bind decodeInstruction = some (.base (.ADD .x14 .x14 .x30)) := by rw [root_getElem?_eq 2783 (by unfold codeLen; omega)]; rfl
theorem dec_2784 : (image.code[2784]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (520 : BitVec 12))) := by rw [root_getElem?_eq 2784 (by unfold codeLen; omega)]; rfl
theorem dec_2785 : (image.code[2785]?).bind decodeInstruction = some (.base (.MUL .x14 .x14 .x10)) := by rw [root_getElem?_eq 2785 (by unfold codeLen; omega)]; rfl
theorem dec_2786 : (image.code[2786]?).bind decodeInstruction = some (.base (.ADD .x10 .x15 .x14)) := by rw [root_getElem?_eq 2786 (by unfold codeLen; omega)]; rfl
theorem dec_2787 : (image.code[2787]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 2787 (by unfold codeLen; omega)]; rfl
theorem dec_2788 : (image.code[2788]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 2788 (by unfold codeLen; omega)]; rfl
theorem dec_2789 : (image.code[2789]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 2789 (by unfold codeLen; omega)]; rfl
theorem dec_2790 : (image.code[2790]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (65 : BitVec 12))) := by rw [root_getElem?_eq 2790 (by unfold codeLen; omega)]; rfl
theorem dec_2791 : (image.code[2791]?).bind decodeInstruction = some (.base (.JAL .x1 (2086384 : BitVec 21))) := by rw [root_getElem?_eq 2791 (by unfold codeLen; omega)]; rfl
theorem dec_2792 : (image.code[2792]?).bind decodeInstruction = some (.base (.JAL .x3 (2093612 : BitVec 21))) := by rw [root_getElem?_eq 2792 (by unfold codeLen; omega)]; rfl
theorem dec_2793 : (image.code[2793]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 2793 (by unfold codeLen; omega)]; rfl
theorem dec_2794 : (image.code[2794]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2794 (by unfold codeLen; omega)]; rfl
theorem dec_2795 : (image.code[2795]?).bind decodeInstruction = some (.base (.SD .x5 .x28 (48 : BitVec 12))) := by rw [root_getElem?_eq 2795 (by unfold codeLen; omega)]; rfl
theorem dec_2796 : (image.code[2796]?).bind decodeInstruction = some (.base (.JAL .x0 (2096668 : BitVec 21))) := by rw [root_getElem?_eq 2796 (by unfold codeLen; omega)]; rfl
theorem dec_2797 : (image.code[2797]?).bind decodeInstruction = some (.base (.JAL .x3 (2093592 : BitVec 21))) := by rw [root_getElem?_eq 2797 (by unfold codeLen; omega)]; rfl
theorem dec_2798 : (image.code[2798]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2798 (by unfold codeLen; omega)]; rfl
theorem dec_2799 : (image.code[2799]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (1 : BitVec 12))) := by rw [root_getElem?_eq 2799 (by unfold codeLen; omega)]; rfl
theorem dec_2800 : (image.code[2800]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (40 : BitVec 12))) := by rw [root_getElem?_eq 2800 (by unfold codeLen; omega)]; rfl
theorem dec_2801 : (image.code[2801]?).bind decodeInstruction = some (.base (.JAL .x0 (2096624 : BitVec 21))) := by rw [root_getElem?_eq 2801 (by unfold codeLen; omega)]; rfl
theorem dec_2802 : (image.code[2802]?).bind decodeInstruction = some (.base (.JAL .x3 (2093572 : BitVec 21))) := by rw [root_getElem?_eq 2802 (by unfold codeLen; omega)]; rfl
theorem dec_2803 : (image.code[2803]?).bind decodeInstruction = some (.base (.SD .x5 .x0 (40 : BitVec 12))) := by rw [root_getElem?_eq 2803 (by unfold codeLen; omega)]; rfl
theorem dec_2804 : (image.code[2804]?).bind decodeInstruction = some (.base (.JAL .x3 (2093564 : BitVec 21))) := by rw [root_getElem?_eq 2804 (by unfold codeLen; omega)]; rfl
theorem dec_2805 : (image.code[2805]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2805 (by unfold codeLen; omega)]; rfl
theorem dec_2806 : (image.code[2806]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (32 : BitVec 12))) := by rw [root_getElem?_eq 2806 (by unfold codeLen; omega)]; rfl
theorem dec_2807 : (image.code[2807]?).bind decodeInstruction = some (.base (.BGE .x7 .x28 (172 : BitVec 13))) := by rw [root_getElem?_eq 2807 (by unfold codeLen; omega)]; rfl
theorem dec_2808 : (image.code[2808]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 2808 (by unfold codeLen; omega)]; rfl
theorem dec_2809 : (image.code[2809]?).bind decodeInstruction = some (.base (.SLLI .x11 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 2809 (by unfold codeLen; omega)]; rfl
theorem dec_2810 : (image.code[2810]?).bind decodeInstruction = some (.base (.JAL .x1 (2086276 : BitVec 21))) := by rw [root_getElem?_eq 2810 (by unfold codeLen; omega)]; rfl
theorem dec_2811 : (image.code[2811]?).bind decodeInstruction = some (.base (.JAL .x3 (2093536 : BitVec 21))) := by rw [root_getElem?_eq 2811 (by unfold codeLen; omega)]; rfl
theorem dec_2812 : (image.code[2812]?).bind decodeInstruction = some (.base (.LD .x29 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 2812 (by unfold codeLen; omega)]; rfl
theorem dec_2813 : (image.code[2813]?).bind decodeInstruction = some (.base (.LD .x30 .x5 (32 : BitVec 12))) := by rw [root_getElem?_eq 2813 (by unfold codeLen; omega)]; rfl
theorem dec_2814 : (image.code[2814]?).bind decodeInstruction = some (.base (.ADDI .x30 .x30 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2814 (by unfold codeLen; omega)]; rfl
theorem dec_2815 : (image.code[2815]?).bind decodeInstruction = some (.base (.ADD .x29 .x29 .x30)) := by rw [root_getElem?_eq 2815 (by unfold codeLen; omega)]; rfl
theorem dec_2816 : (image.code[2816]?).bind decodeInstruction = some (.base (.MUL .x29 .x29 .x18)) := by rw [root_getElem?_eq 2816 (by unfold codeLen; omega)]; rfl
theorem dec_2817 : (image.code[2817]?).bind decodeInstruction = some (.base (.ADD .x11 .x23 .x29)) := by rw [root_getElem?_eq 2817 (by unfold codeLen; omega)]; rfl
theorem dec_2818 : (image.code[2818]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (512 : BitVec 12))) := by rw [root_getElem?_eq 2818 (by unfold codeLen; omega)]; rfl
theorem dec_2819 : (image.code[2819]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2819 (by unfold codeLen; omega)]; rfl
theorem dec_2820 : (image.code[2820]?).bind decodeInstruction = some (.base (.JAL .x1 (2086268 : BitVec 21))) := by rw [root_getElem?_eq 2820 (by unfold codeLen; omega)]; rfl
theorem dec_2821 : (image.code[2821]?).bind decodeInstruction = some (.base (.JAL .x3 (2093496 : BitVec 21))) := by rw [root_getElem?_eq 2821 (by unfold codeLen; omega)]; rfl
theorem dec_2822 : (image.code[2822]?).bind decodeInstruction = some (.base (.LD .x29 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 2822 (by unfold codeLen; omega)]; rfl
theorem dec_2823 : (image.code[2823]?).bind decodeInstruction = some (.base (.LD .x30 .x5 (32 : BitVec 12))) := by rw [root_getElem?_eq 2823 (by unfold codeLen; omega)]; rfl
theorem dec_2824 : (image.code[2824]?).bind decodeInstruction = some (.base (.ADDI .x30 .x30 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2824 (by unfold codeLen; omega)]; rfl
theorem dec_2825 : (image.code[2825]?).bind decodeInstruction = some (.base (.ADD .x29 .x29 .x30)) := by rw [root_getElem?_eq 2825 (by unfold codeLen; omega)]; rfl
theorem dec_2826 : (image.code[2826]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2826 (by unfold codeLen; omega)]; rfl
theorem dec_2827 : (image.code[2827]?).bind decodeInstruction = some (.base (.SUB .x29 .x29 .x7)) := by rw [root_getElem?_eq 2827 (by unfold codeLen; omega)]; rfl
theorem dec_2828 : (image.code[2828]?).bind decodeInstruction = some (.base (.MUL .x29 .x29 .x18)) := by rw [root_getElem?_eq 2828 (by unfold codeLen; omega)]; rfl
theorem dec_2829 : (image.code[2829]?).bind decodeInstruction = some (.base (.ADD .x12 .x23 .x29)) := by rw [root_getElem?_eq 2829 (by unfold codeLen; omega)]; rfl
theorem dec_2830 : (image.code[2830]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 2830 (by unfold codeLen; omega)]; rfl
theorem dec_2831 : (image.code[2831]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2831 (by unfold codeLen; omega)]; rfl
theorem dec_2832 : (image.code[2832]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2832 (by unfold codeLen; omega)]; rfl
theorem dec_2833 : (image.code[2833]?).bind decodeInstruction = some (.base (.ADDI .x11 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 2833 (by unfold codeLen; omega)]; rfl
theorem dec_2834 : (image.code[2834]?).bind decodeInstruction = some (.base (.JAL .x1 (2087860 : BitVec 21))) := by rw [root_getElem?_eq 2834 (by unfold codeLen; omega)]; rfl
theorem dec_2835 : (image.code[2835]?).bind decodeInstruction = some (.base (.JAL .x3 (2093440 : BitVec 21))) := by rw [root_getElem?_eq 2835 (by unfold codeLen; omega)]; rfl
theorem dec_2836 : (image.code[2836]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2836 (by unfold codeLen; omega)]; rfl
theorem dec_2837 : (image.code[2837]?).bind decodeInstruction = some (.base (.MUL .x7 .x7 .x18)) := by rw [root_getElem?_eq 2837 (by unfold codeLen; omega)]; rfl
theorem dec_2838 : (image.code[2838]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 2838 (by unfold codeLen; omega)]; rfl
theorem dec_2839 : (image.code[2839]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by rw [root_getElem?_eq 2839 (by unfold codeLen; omega)]; rfl
theorem dec_2840 : (image.code[2840]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 2840 (by unfold codeLen; omega)]; rfl
theorem dec_2841 : (image.code[2841]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 2841 (by unfold codeLen; omega)]; rfl
theorem dec_2842 : (image.code[2842]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 2842 (by unfold codeLen; omega)]; rfl
theorem dec_2843 : (image.code[2843]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2843 (by unfold codeLen; omega)]; rfl
theorem dec_2844 : (image.code[2844]?).bind decodeInstruction = some (.base (.JAL .x1 (2086172 : BitVec 21))) := by rw [root_getElem?_eq 2844 (by unfold codeLen; omega)]; rfl
theorem dec_2845 : (image.code[2845]?).bind decodeInstruction = some (.base (.JAL .x3 (2093400 : BitVec 21))) := by rw [root_getElem?_eq 2845 (by unfold codeLen; omega)]; rfl
theorem dec_2846 : (image.code[2846]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2846 (by unfold codeLen; omega)]; rfl
theorem dec_2847 : (image.code[2847]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (1 : BitVec 12))) := by rw [root_getElem?_eq 2847 (by unfold codeLen; omega)]; rfl
theorem dec_2848 : (image.code[2848]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (40 : BitVec 12))) := by rw [root_getElem?_eq 2848 (by unfold codeLen; omega)]; rfl
theorem dec_2849 : (image.code[2849]?).bind decodeInstruction = some (.base (.JAL .x0 (2096972 : BitVec 21))) := by rw [root_getElem?_eq 2849 (by unfold codeLen; omega)]; rfl
theorem dec_2850 : (image.code[2850]?).bind decodeInstruction = some (.base (.JAL .x3 (2093380 : BitVec 21))) := by rw [root_getElem?_eq 2850 (by unfold codeLen; omega)]; rfl
theorem dec_2851 : (image.code[2851]?).bind decodeInstruction = some (.base (.LD .x1 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 2851 (by unfold codeLen; omega)]; rfl
theorem dec_2852 : (image.code[2852]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2852 (by unfold codeLen; omega)]; rfl
theorem dec_2853 : (image.code[2853]?).bind decodeInstruction = some (.base (.JAL .x3 (2093368 : BitVec 21))) := by rw [root_getElem?_eq 2853 (by unfold codeLen; omega)]; rfl
theorem dec_2854 : (image.code[2854]?).bind decodeInstruction = some (.base (.SD .x5 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2854 (by unfold codeLen; omega)]; rfl
theorem dec_2855 : (image.code[2855]?).bind decodeInstruction = some (.base (.SD .x5 .x10 (24 : BitVec 12))) := by rw [root_getElem?_eq 2855 (by unfold codeLen; omega)]; rfl
theorem dec_2856 : (image.code[2856]?).bind decodeInstruction = some (.base (.SD .x5 .x11 (32 : BitVec 12))) := by rw [root_getElem?_eq 2856 (by unfold codeLen; omega)]; rfl
theorem dec_2857 : (image.code[2857]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (96 : BitVec 12))) := by rw [root_getElem?_eq 2857 (by unfold codeLen; omega)]; rfl
theorem dec_2858 : (image.code[2858]?).bind decodeInstruction = some (.base (.LD .x6 .x6 (72 : BitVec 12))) := by rw [root_getElem?_eq 2858 (by unfold codeLen; omega)]; rfl
theorem dec_2859 : (image.code[2859]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 2859 (by unfold codeLen; omega)]; rfl
theorem dec_2860 : (image.code[2860]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2860 (by unfold codeLen; omega)]; rfl
theorem dec_2861 : (image.code[2861]?).bind decodeInstruction = some (.base (.BGE .x28 .x11 (44 : BitVec 13))) := by rw [root_getElem?_eq 2861 (by unfold codeLen; omega)]; rfl
theorem dec_2862 : (image.code[2862]?).bind decodeInstruction = some (.base (.ADDI .x29 .x11 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2862 (by unfold codeLen; omega)]; rfl
theorem dec_2863 : (image.code[2863]?).bind decodeInstruction = some (.base (.SUB .x29 .x29 .x28)) := by rw [root_getElem?_eq 2863 (by unfold codeLen; omega)]; rfl
theorem dec_2864 : (image.code[2864]?).bind decodeInstruction = some (.base (.SLLI .x29 .x29 (4 : BitVec 6))) := by rw [root_getElem?_eq 2864 (by unfold codeLen; omega)]; rfl
theorem dec_2865 : (image.code[2865]?).bind decodeInstruction = some (.base (.ADD .x30 .x6 .x29)) := by rw [root_getElem?_eq 2865 (by unfold codeLen; omega)]; rfl
theorem dec_2866 : (image.code[2866]?).bind decodeInstruction = some (.base (.LD .x31 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 2866 (by unfold codeLen; omega)]; rfl
theorem dec_2867 : (image.code[2867]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 2867 (by unfold codeLen; omega)]; rfl
theorem dec_2868 : (image.code[2868]?).bind decodeInstruction = some (.base (.ADD .x30 .x7 .x29)) := by rw [root_getElem?_eq 2868 (by unfold codeLen; omega)]; rfl
theorem dec_2869 : (image.code[2869]?).bind decodeInstruction = some (.base (.SD .x30 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 2869 (by unfold codeLen; omega)]; rfl
theorem dec_2870 : (image.code[2870]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 2870 (by unfold codeLen; omega)]; rfl
theorem dec_2871 : (image.code[2871]?).bind decodeInstruction = some (.base (.JAL .x0 (2097112 : BitVec 21))) := by rw [root_getElem?_eq 2871 (by unfold codeLen; omega)]; rfl
theorem dec_2872 : (image.code[2872]?).bind decodeInstruction = some (.base (.JAL .x3 (2093292 : BitVec 21))) := by rw [root_getElem?_eq 2872 (by unfold codeLen; omega)]; rfl
theorem dec_2873 : (image.code[2873]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 2873 (by unfold codeLen; omega)]; rfl
theorem dec_2874 : (image.code[2874]?).bind decodeInstruction = some (.base (.LD .x11 .x5 (32 : BitVec 12))) := by rw [root_getElem?_eq 2874 (by unfold codeLen; omega)]; rfl
theorem dec_2875 : (image.code[2875]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2875 (by unfold codeLen; omega)]; rfl
theorem dec_2876 : (image.code[2876]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2876 (by unfold codeLen; omega)]; rfl
theorem dec_2877 : (image.code[2877]?).bind decodeInstruction = some (.base (.ADDI .x14 .x11 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2877 (by unfold codeLen; omega)]; rfl
theorem dec_2878 : (image.code[2878]?).bind decodeInstruction = some (.base (.ADDI .x15 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2878 (by unfold codeLen; omega)]; rfl
theorem dec_2879 : (image.code[2879]?).bind decodeInstruction = some (.base (.BGE .x28 .x11 (60 : BitVec 13))) := by rw [root_getElem?_eq 2879 (by unfold codeLen; omega)]; rfl
theorem dec_2880 : (image.code[2880]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 2880 (by unfold codeLen; omega)]; rfl
theorem dec_2881 : (image.code[2881]?).bind decodeInstruction = some (.base (.ADD .x30 .x7 .x29)) := by rw [root_getElem?_eq 2881 (by unfold codeLen; omega)]; rfl
theorem dec_2882 : (image.code[2882]?).bind decodeInstruction = some (.base (.LD .x31 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 2882 (by unfold codeLen; omega)]; rfl
theorem dec_2883 : (image.code[2883]?).bind decodeInstruction = some (.base (.BEQ .x31 .x0 (36 : BitVec 13))) := by rw [root_getElem?_eq 2883 (by unfold codeLen; omega)]; rfl
theorem dec_2884 : (image.code[2884]?).bind decodeInstruction = some (.base (.ADDI .x16 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 2884 (by unfold codeLen; omega)]; rfl
theorem dec_2885 : (image.code[2885]?).bind decodeInstruction = some (.base (.BGE .x16 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 2885 (by unfold codeLen; omega)]; rfl
theorem dec_2886 : (image.code[2886]?).bind decodeInstruction = some (.base (.SUB .x16 .x0 .x16)) := by rw [root_getElem?_eq 2886 (by unfold codeLen; omega)]; rfl
theorem dec_2887 : (image.code[2887]?).bind decodeInstruction = some (.base (.BEQ .x13 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 2887 (by unfold codeLen; omega)]; rfl
theorem dec_2888 : (image.code[2888]?).bind decodeInstruction = some (.base (.BGE .x16 .x15 (12 : BitVec 13))) := by rw [root_getElem?_eq 2888 (by unfold codeLen; omega)]; rfl
theorem dec_2889 : (image.code[2889]?).bind decodeInstruction = some (.base (.ADDI .x14 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 2889 (by unfold codeLen; omega)]; rfl
theorem dec_2890 : (image.code[2890]?).bind decodeInstruction = some (.base (.ADDI .x15 .x16 (0 : BitVec 12))) := by rw [root_getElem?_eq 2890 (by unfold codeLen; omega)]; rfl
theorem dec_2891 : (image.code[2891]?).bind decodeInstruction = some (.base (.ADDI .x13 .x13 (1 : BitVec 12))) := by rw [root_getElem?_eq 2891 (by unfold codeLen; omega)]; rfl
theorem dec_2892 : (image.code[2892]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 2892 (by unfold codeLen; omega)]; rfl
theorem dec_2893 : (image.code[2893]?).bind decodeInstruction = some (.base (.JAL .x0 (2097096 : BitVec 21))) := by rw [root_getElem?_eq 2893 (by unfold codeLen; omega)]; rfl
theorem dec_2894 : (image.code[2894]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 2894 (by unfold codeLen; omega)]; rfl
theorem dec_2895 : (image.code[2895]?).bind decodeInstruction = some (.base (.BLT .x6 .x13 (32 : BitVec 13))) := by rw [root_getElem?_eq 2895 (by unfold codeLen; omega)]; rfl
theorem dec_2896 : (image.code[2896]?).bind decodeInstruction = some (.base (.ADDI .x6 .x11 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2896 (by unfold codeLen; omega)]; rfl
theorem dec_2897 : (image.code[2897]?).bind decodeInstruction = some (.base (.BEQ .x14 .x6 (188 : BitVec 13))) := by rw [root_getElem?_eq 2897 (by unfold codeLen; omega)]; rfl
theorem dec_2898 : (image.code[2898]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 2898 (by unfold codeLen; omega)]; rfl
theorem dec_2899 : (image.code[2899]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x14)) := by rw [root_getElem?_eq 2899 (by unfold codeLen; omega)]; rfl
theorem dec_2900 : (image.code[2900]?).bind decodeInstruction = some (.base (.ADD .x11 .x28 .x6)) := by rw [root_getElem?_eq 2900 (by unfold codeLen; omega)]; rfl
theorem dec_2901 : (image.code[2901]?).bind decodeInstruction = some (.base (.JAL .x1 (2092836 : BitVec 21))) := by rw [root_getElem?_eq 2901 (by unfold codeLen; omega)]; rfl
theorem dec_2902 : (image.code[2902]?).bind decodeInstruction = some (.base (.JAL .x0 (168 : BitVec 21))) := by rw [root_getElem?_eq 2902 (by unfold codeLen; omega)]; rfl
theorem dec_2903 : (image.code[2903]?).bind decodeInstruction = some (.base (.SD .x5 .x14 (48 : BitVec 12))) := by rw [root_getElem?_eq 2903 (by unfold codeLen; omega)]; rfl
theorem dec_2904 : (image.code[2904]?).bind decodeInstruction = some (.base (.SD .x5 .x0 (40 : BitVec 12))) := by rw [root_getElem?_eq 2904 (by unfold codeLen; omega)]; rfl
theorem dec_2905 : (image.code[2905]?).bind decodeInstruction = some (.base (.JAL .x3 (2093160 : BitVec 21))) := by rw [root_getElem?_eq 2905 (by unfold codeLen; omega)]; rfl
theorem dec_2906 : (image.code[2906]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2906 (by unfold codeLen; omega)]; rfl
theorem dec_2907 : (image.code[2907]?).bind decodeInstruction = some (.base (.LD .x11 .x5 (32 : BitVec 12))) := by rw [root_getElem?_eq 2907 (by unfold codeLen; omega)]; rfl
theorem dec_2908 : (image.code[2908]?).bind decodeInstruction = some (.base (.BGE .x28 .x11 (8048 : BitVec 13))) := by rw [root_getElem?_eq 2908 (by unfold codeLen; omega)]; rfl
theorem dec_2909 : (image.code[2909]?).bind decodeInstruction = some (.base (.LD .x14 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 2909 (by unfold codeLen; omega)]; rfl
theorem dec_2910 : (image.code[2910]?).bind decodeInstruction = some (.base (.BEQ .x28 .x14 (116 : BitVec 13))) := by rw [root_getElem?_eq 2910 (by unfold codeLen; omega)]; rfl
theorem dec_2911 : (image.code[2911]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 2911 (by unfold codeLen; omega)]; rfl
theorem dec_2912 : (image.code[2912]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 2912 (by unfold codeLen; omega)]; rfl
theorem dec_2913 : (image.code[2913]?).bind decodeInstruction = some (.base (.ADD .x30 .x7 .x29)) := by rw [root_getElem?_eq 2913 (by unfold codeLen; omega)]; rfl
theorem dec_2914 : (image.code[2914]?).bind decodeInstruction = some (.base (.LD .x31 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 2914 (by unfold codeLen; omega)]; rfl
theorem dec_2915 : (image.code[2915]?).bind decodeInstruction = some (.base (.BEQ .x31 .x0 (96 : BitVec 13))) := by rw [root_getElem?_eq 2915 (by unfold codeLen; omega)]; rfl
theorem dec_2916 : (image.code[2916]?).bind decodeInstruction = some (.base (.SLLI .x29 .x14 (3 : BitVec 6))) := by rw [root_getElem?_eq 2916 (by unfold codeLen; omega)]; rfl
theorem dec_2917 : (image.code[2917]?).bind decodeInstruction = some (.base (.ADD .x15 .x7 .x29)) := by rw [root_getElem?_eq 2917 (by unfold codeLen; omega)]; rfl
theorem dec_2918 : (image.code[2918]?).bind decodeInstruction = some (.base (.LD .x29 .x15 (0 : BitVec 12))) := by rw [root_getElem?_eq 2918 (by unfold codeLen; omega)]; rfl
theorem dec_2919 : (image.code[2919]?).bind decodeInstruction = some (.base (.ADDI .x13 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 2919 (by unfold codeLen; omega)]; rfl
theorem dec_2920 : (image.code[2920]?).bind decodeInstruction = some (.base (.BGE .x13 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 2920 (by unfold codeLen; omega)]; rfl
theorem dec_2921 : (image.code[2921]?).bind decodeInstruction = some (.base (.SUB .x13 .x0 .x13)) := by rw [root_getElem?_eq 2921 (by unfold codeLen; omega)]; rfl
theorem dec_2922 : (image.code[2922]?).bind decodeInstruction = some (.base (.ADDI .x16 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 2922 (by unfold codeLen; omega)]; rfl
theorem dec_2923 : (image.code[2923]?).bind decodeInstruction = some (.base (.BGE .x16 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 2923 (by unfold codeLen; omega)]; rfl
theorem dec_2924 : (image.code[2924]?).bind decodeInstruction = some (.base (.SUB .x16 .x0 .x16)) := by rw [root_getElem?_eq 2924 (by unfold codeLen; omega)]; rfl
theorem dec_2925 : (image.code[2925]?).bind decodeInstruction = some (.base (.SRLI .x15 .x13 (1 : BitVec 6))) := by rw [root_getElem?_eq 2925 (by unfold codeLen; omega)]; rfl
theorem dec_2926 : (image.code[2926]?).bind decodeInstruction = some (.base (.ADD .x16 .x16 .x15)) := by rw [root_getElem?_eq 2926 (by unfold codeLen; omega)]; rfl
theorem dec_2927 : (image.code[2927]?).bind decodeInstruction = some (.base (.DIVU .x12 .x16 .x13)) := by rw [root_getElem?_eq 2927 (by unfold codeLen; omega)]; rfl
theorem dec_2928 : (image.code[2928]?).bind decodeInstruction = some (.base (.XOR .x15 .x31 .x29)) := by rw [root_getElem?_eq 2928 (by unfold codeLen; omega)]; rfl
theorem dec_2929 : (image.code[2929]?).bind decodeInstruction = some (.base (.BGE .x15 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 2929 (by unfold codeLen; omega)]; rfl
theorem dec_2930 : (image.code[2930]?).bind decodeInstruction = some (.base (.SUB .x12 .x0 .x12)) := by rw [root_getElem?_eq 2930 (by unfold codeLen; omega)]; rfl
theorem dec_2931 : (image.code[2931]?).bind decodeInstruction = some (.base (.MUL .x15 .x12 .x29)) := by rw [root_getElem?_eq 2931 (by unfold codeLen; omega)]; rfl
theorem dec_2932 : (image.code[2932]?).bind decodeInstruction = some (.base (.SUB .x31 .x31 .x15)) := by rw [root_getElem?_eq 2932 (by unfold codeLen; omega)]; rfl
theorem dec_2933 : (image.code[2933]?).bind decodeInstruction = some (.base (.SD .x30 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 2933 (by unfold codeLen; omega)]; rfl
theorem dec_2934 : (image.code[2934]?).bind decodeInstruction = some (.base (.SUB .x12 .x0 .x12)) := by rw [root_getElem?_eq 2934 (by unfold codeLen; omega)]; rfl
theorem dec_2935 : (image.code[2935]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 2935 (by unfold codeLen; omega)]; rfl
theorem dec_2936 : (image.code[2936]?).bind decodeInstruction = some (.base (.ADD .x10 .x6 .x28)) := by rw [root_getElem?_eq 2936 (by unfold codeLen; omega)]; rfl
theorem dec_2937 : (image.code[2937]?).bind decodeInstruction = some (.base (.ADD .x11 .x6 .x14)) := by rw [root_getElem?_eq 2937 (by unfold codeLen; omega)]; rfl
theorem dec_2938 : (image.code[2938]?).bind decodeInstruction = some (.base (.JAL .x1 (2092744 : BitVec 21))) := by rw [root_getElem?_eq 2938 (by unfold codeLen; omega)]; rfl
theorem dec_2939 : (image.code[2939]?).bind decodeInstruction = some (.base (.JAL .x3 (2093024 : BitVec 21))) := by rw [root_getElem?_eq 2939 (by unfold codeLen; omega)]; rfl
theorem dec_2940 : (image.code[2940]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2940 (by unfold codeLen; omega)]; rfl
theorem dec_2941 : (image.code[2941]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 2941 (by unfold codeLen; omega)]; rfl
theorem dec_2942 : (image.code[2942]?).bind decodeInstruction = some (.base (.SD .x5 .x28 (40 : BitVec 12))) := by rw [root_getElem?_eq 2942 (by unfold codeLen; omega)]; rfl
theorem dec_2943 : (image.code[2943]?).bind decodeInstruction = some (.base (.JAL .x0 (2097000 : BitVec 21))) := by rw [root_getElem?_eq 2943 (by unfold codeLen; omega)]; rfl
theorem dec_2944 : (image.code[2944]?).bind decodeInstruction = some (.base (.JAL .x3 (2093004 : BitVec 21))) := by rw [root_getElem?_eq 2944 (by unfold codeLen; omega)]; rfl
theorem dec_2945 : (image.code[2945]?).bind decodeInstruction = some (.base (.LD .x1 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 2945 (by unfold codeLen; omega)]; rfl
theorem dec_2946 : (image.code[2946]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2946 (by unfold codeLen; omega)]; rfl
theorem dec_2947 : (image.code[2947]?).bind decodeInstruction = some (.base (.JAL .x3 (2092992 : BitVec 21))) := by rw [root_getElem?_eq 2947 (by unfold codeLen; omega)]; rfl
theorem dec_2948 : (image.code[2948]?).bind decodeInstruction = some (.base (.SD .x5 .x1 (200 : BitVec 12))) := by rw [root_getElem?_eq 2948 (by unfold codeLen; omega)]; rfl
theorem dec_2949 : (image.code[2949]?).bind decodeInstruction = some (.base (.SD .x5 .x10 (208 : BitVec 12))) := by rw [root_getElem?_eq 2949 (by unfold codeLen; omega)]; rfl
theorem dec_2950 : (image.code[2950]?).bind decodeInstruction = some (.base (.SD .x5 .x11 (216 : BitVec 12))) := by rw [root_getElem?_eq 2950 (by unfold codeLen; omega)]; rfl
theorem dec_2951 : (image.code[2951]?).bind decodeInstruction = some (.base (.SD .x5 .x12 (224 : BitVec 12))) := by rw [root_getElem?_eq 2951 (by unfold codeLen; omega)]; rfl
theorem dec_2952 : (image.code[2952]?).bind decodeInstruction = some (.base (.BNE .x10 .x0 (192 : BitVec 13))) := by rw [root_getElem?_eq 2952 (by unfold codeLen; omega)]; rfl
theorem dec_2953 : (image.code[2953]?).bind decodeInstruction = some (.base (.ADDI .x10 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 2953 (by unfold codeLen; omega)]; rfl
theorem dec_2954 : (image.code[2954]?).bind decodeInstruction = some (.base (.ADDI .x11 .x12 (0 : BitVec 12))) := by rw [root_getElem?_eq 2954 (by unfold codeLen; omega)]; rfl
theorem dec_2955 : (image.code[2955]?).bind decodeInstruction = some (.base (.JAL .x1 (2093672 : BitVec 21))) := by rw [root_getElem?_eq 2955 (by unfold codeLen; omega)]; rfl
theorem dec_2956 : (image.code[2956]?).bind decodeInstruction = some (.base (.JAL .x3 (2092956 : BitVec 21))) := by rw [root_getElem?_eq 2956 (by unfold codeLen; omega)]; rfl
theorem dec_2957 : (image.code[2957]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (104 : BitVec 12))) := by rw [root_getElem?_eq 2957 (by unfold codeLen; omega)]; rfl
theorem dec_2958 : (image.code[2958]?).bind decodeInstruction = some (.base (.LD .x11 .x6 (104 : BitVec 12))) := by rw [root_getElem?_eq 2958 (by unfold codeLen; omega)]; rfl
theorem dec_2959 : (image.code[2959]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 2959 (by unfold codeLen; omega)]; rfl
theorem dec_2960 : (image.code[2960]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2960 (by unfold codeLen; omega)]; rfl
theorem dec_2961 : (image.code[2961]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2961 (by unfold codeLen; omega)]; rfl
theorem dec_2962 : (image.code[2962]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (1817 : BitVec 12))) := by rw [root_getElem?_eq 2962 (by unfold codeLen; omega)]; rfl
theorem dec_2963 : (image.code[2963]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2963 (by unfold codeLen; omega)]; rfl
theorem dec_2964 : (image.code[2964]?).bind decodeInstruction = some (.base (.JAL .x1 (2088324 : BitVec 21))) := by rw [root_getElem?_eq 2964 (by unfold codeLen; omega)]; rfl
theorem dec_2965 : (image.code[2965]?).bind decodeInstruction = some (.base (.JAL .x3 (2092920 : BitVec 21))) := by rw [root_getElem?_eq 2965 (by unfold codeLen; omega)]; rfl
theorem dec_2966 : (image.code[2966]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (216 : BitVec 12))) := by rw [root_getElem?_eq 2966 (by unfold codeLen; omega)]; rfl
theorem dec_2967 : (image.code[2967]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (224 : BitVec 12))) := by rw [root_getElem?_eq 2967 (by unfold codeLen; omega)]; rfl
theorem dec_2968 : (image.code[2968]?).bind decodeInstruction = some (.base (.SUB .x6 .x6 .x7)) := by rw [root_getElem?_eq 2968 (by unfold codeLen; omega)]; rfl
theorem dec_2969 : (image.code[2969]?).bind decodeInstruction = some (.base (.MUL .x7 .x7 .x18)) := by rw [root_getElem?_eq 2969 (by unfold codeLen; omega)]; rfl
theorem dec_2970 : (image.code[2970]?).bind decodeInstruction = some (.base (.ADD .x11 .x23 .x7)) := by rw [root_getElem?_eq 2970 (by unfold codeLen; omega)]; rfl
theorem dec_2971 : (image.code[2971]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (18 : BitVec 12))) := by rw [root_getElem?_eq 2971 (by unfold codeLen; omega)]; rfl
theorem dec_2972 : (image.code[2972]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2972 (by unfold codeLen; omega)]; rfl
theorem dec_2973 : (image.code[2973]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2973 (by unfold codeLen; omega)]; rfl
theorem dec_2974 : (image.code[2974]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (1816 : BitVec 12))) := by rw [root_getElem?_eq 2974 (by unfold codeLen; omega)]; rfl
theorem dec_2975 : (image.code[2975]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (32 : BitVec 12))) := by rw [root_getElem?_eq 2975 (by unfold codeLen; omega)]; rfl
theorem dec_2976 : (image.code[2976]?).bind decodeInstruction = some (.base (.BLT .x7 .x6 (8 : BitVec 13))) := by rw [root_getElem?_eq 2976 (by unfold codeLen; omega)]; rfl
theorem dec_2977 : (image.code[2977]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (1816 : BitVec 12))) := by rw [root_getElem?_eq 2977 (by unfold codeLen; omega)]; rfl
theorem dec_2978 : (image.code[2978]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2978 (by unfold codeLen; omega)]; rfl
theorem dec_2979 : (image.code[2979]?).bind decodeInstruction = some (.base (.JAL .x1 (2088264 : BitVec 21))) := by rw [root_getElem?_eq 2979 (by unfold codeLen; omega)]; rfl
theorem dec_2980 : (image.code[2980]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 2980 (by unfold codeLen; omega)]; rfl
theorem dec_2981 : (image.code[2981]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2981 (by unfold codeLen; omega)]; rfl
theorem dec_2982 : (image.code[2982]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2982 (by unfold codeLen; omega)]; rfl
theorem dec_2983 : (image.code[2983]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (18 : BitVec 12))) := by rw [root_getElem?_eq 2983 (by unfold codeLen; omega)]; rfl
theorem dec_2984 : (image.code[2984]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 2984 (by unfold codeLen; omega)]; rfl
theorem dec_2985 : (image.code[2985]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 2985 (by unfold codeLen; omega)]; rfl
theorem dec_2986 : (image.code[2986]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2986 (by unfold codeLen; omega)]; rfl
theorem dec_2987 : (image.code[2987]?).bind decodeInstruction = some (.base (.JAL .x1 (2085928 : BitVec 21))) := by rw [root_getElem?_eq 2987 (by unfold codeLen; omega)]; rfl
theorem dec_2988 : (image.code[2988]?).bind decodeInstruction = some (.base (.BGE .x10 .x0 (372 : BitVec 13))) := by rw [root_getElem?_eq 2988 (by unfold codeLen; omega)]; rfl
theorem dec_2989 : (image.code[2989]?).bind decodeInstruction = some (.base (.JAL .x3 (2092824 : BitVec 21))) := by rw [root_getElem?_eq 2989 (by unfold codeLen; omega)]; rfl
theorem dec_2990 : (image.code[2990]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (216 : BitVec 12))) := by rw [root_getElem?_eq 2990 (by unfold codeLen; omega)]; rfl
theorem dec_2991 : (image.code[2991]?).bind decodeInstruction = some (.base (.LD .x12 .x5 (224 : BitVec 12))) := by rw [root_getElem?_eq 2991 (by unfold codeLen; omega)]; rfl
theorem dec_2992 : (image.code[2992]?).bind decodeInstruction = some (.base (.SUB .x11 .x12 .x10)) := by rw [root_getElem?_eq 2992 (by unfold codeLen; omega)]; rfl
theorem dec_2993 : (image.code[2993]?).bind decodeInstruction = some (.base (.JAL .x1 (2095308 : BitVec 21))) := by rw [root_getElem?_eq 2993 (by unfold codeLen; omega)]; rfl
theorem dec_2994 : (image.code[2994]?).bind decodeInstruction = some (.base (.JAL .x3 (2092804 : BitVec 21))) := by rw [root_getElem?_eq 2994 (by unfold codeLen; omega)]; rfl
theorem dec_2995 : (image.code[2995]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (216 : BitVec 12))) := by rw [root_getElem?_eq 2995 (by unfold codeLen; omega)]; rfl
theorem dec_2996 : (image.code[2996]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (1 : BitVec 12))) := by rw [root_getElem?_eq 2996 (by unfold codeLen; omega)]; rfl
theorem dec_2997 : (image.code[2997]?).bind decodeInstruction = some (.base (.JAL .x4 (2092920 : BitVec 21))) := by rw [root_getElem?_eq 2997 (by unfold codeLen; omega)]; rfl
theorem dec_2998 : (image.code[2998]?).bind decodeInstruction = some (.base (.JAL .x1 (2089028 : BitVec 21))) := by rw [root_getElem?_eq 2998 (by unfold codeLen; omega)]; rfl
theorem dec_2999 : (image.code[2999]?).bind decodeInstruction = some (.base (.JAL .x0 (312 : BitVec 21))) := by rw [root_getElem?_eq 2999 (by unfold codeLen; omega)]; rfl

end HermiteSVP.Gen
