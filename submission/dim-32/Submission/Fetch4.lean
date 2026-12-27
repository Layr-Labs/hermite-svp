import Submission.Code

/-! Decoded RV64IM instruction lemmas [2560..2872]. -/
namespace HermiteSVP.Gen

open Riscv RiscvZkvm.Rv64

theorem dec_2560 : (image.code[2560]?).bind decodeInstruction = some (.base (.SLLI .x12 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 2560 (by unfold codeLen; omega)]; rfl
theorem dec_2561 : (image.code[2561]?).bind decodeInstruction = some (.base (.JAL .x1 (2087632 : BitVec 21))) := by rw [root_getElem?_eq 2561 (by unfold codeLen; omega)]; rfl
theorem dec_2562 : (image.code[2562]?).bind decodeInstruction = some (.base (.BGE .x10 .x0 (7432 : BitVec 13))) := by rw [root_getElem?_eq 2562 (by unfold codeLen; omega)]; rfl
theorem dec_2563 : (image.code[2563]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (408 : BitVec 12))) := by rw [root_getElem?_eq 2563 (by unfold codeLen; omega)]; rfl
theorem dec_2564 : (image.code[2564]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (272 : BitVec 12))) := by rw [root_getElem?_eq 2564 (by unfold codeLen; omega)]; rfl
theorem dec_2565 : (image.code[2565]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2565 (by unfold codeLen; omega)]; rfl
theorem dec_2566 : (image.code[2566]?).bind decodeInstruction = some (.base (.BEQ .x5 .x6 (24 : BitVec 13))) := by rw [root_getElem?_eq 2566 (by unfold codeLen; omega)]; rfl
theorem dec_2567 : (image.code[2567]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2567 (by unfold codeLen; omega)]; rfl
theorem dec_2568 : (image.code[2568]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (408 : BitVec 12))) := by rw [root_getElem?_eq 2568 (by unfold codeLen; omega)]; rfl
theorem dec_2569 : (image.code[2569]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 2569 (by unfold codeLen; omega)]; rfl
theorem dec_2570 : (image.code[2570]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (416 : BitVec 12))) := by rw [root_getElem?_eq 2570 (by unfold codeLen; omega)]; rfl
theorem dec_2571 : (image.code[2571]?).bind decodeInstruction = some (.base (.JAL .x0 (2095316 : BitVec 21))) := by rw [root_getElem?_eq 2571 (by unfold codeLen; omega)]; rfl
theorem dec_2572 : (image.code[2572]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (264 : BitVec 12))) := by rw [root_getElem?_eq 2572 (by unfold codeLen; omega)]; rfl
theorem dec_2573 : (image.code[2573]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (424 : BitVec 12))) := by rw [root_getElem?_eq 2573 (by unfold codeLen; omega)]; rfl
theorem dec_2574 : (image.code[2574]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (424 : BitVec 12))) := by rw [root_getElem?_eq 2574 (by unfold codeLen; omega)]; rfl
theorem dec_2575 : (image.code[2575]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (272 : BitVec 12))) := by rw [root_getElem?_eq 2575 (by unfold codeLen; omega)]; rfl
theorem dec_2576 : (image.code[2576]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (7376 : BitVec 13))) := by rw [root_getElem?_eq 2576 (by unfold codeLen; omega)]; rfl
theorem dec_2577 : (image.code[2577]?).bind decodeInstruction = some (.base (.MUL .x28 .x5 .x18)) := by rw [root_getElem?_eq 2577 (by unfold codeLen; omega)]; rfl
theorem dec_2578 : (image.code[2578]?).bind decodeInstruction = some (.base (.ADD .x10 .x23 .x28)) := by rw [root_getElem?_eq 2578 (by unfold codeLen; omega)]; rfl
theorem dec_2579 : (image.code[2579]?).bind decodeInstruction = some (.base (.ADDI .x11 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2579 (by unfold codeLen; omega)]; rfl
theorem dec_2580 : (image.code[2580]?).bind decodeInstruction = some (.base (.JAL .x1 (2087508 : BitVec 21))) := by rw [root_getElem?_eq 2580 (by unfold codeLen; omega)]; rfl
theorem dec_2581 : (image.code[2581]?).bind decodeInstruction = some (.base (.BEQ .x10 .x0 (20 : BitVec 13))) := by rw [root_getElem?_eq 2581 (by unfold codeLen; omega)]; rfl
theorem dec_2582 : (image.code[2582]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (424 : BitVec 12))) := by rw [root_getElem?_eq 2582 (by unfold codeLen; omega)]; rfl
theorem dec_2583 : (image.code[2583]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2583 (by unfold codeLen; omega)]; rfl
theorem dec_2584 : (image.code[2584]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (424 : BitVec 12))) := by rw [root_getElem?_eq 2584 (by unfold codeLen; omega)]; rfl
theorem dec_2585 : (image.code[2585]?).bind decodeInstruction = some (.base (.JAL .x0 (2097108 : BitVec 21))) := by rw [root_getElem?_eq 2585 (by unfold codeLen; omega)]; rfl
theorem dec_2586 : (image.code[2586]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (272 : BitVec 12))) := by rw [root_getElem?_eq 2586 (by unfold codeLen; omega)]; rfl
theorem dec_2587 : (image.code[2587]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 2587 (by unfold codeLen; omega)]; rfl
theorem dec_2588 : (image.code[2588]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x8)) := by rw [root_getElem?_eq 2588 (by unfold codeLen; omega)]; rfl
theorem dec_2589 : (image.code[2589]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x5)) := by rw [root_getElem?_eq 2589 (by unfold codeLen; omega)]; rfl
theorem dec_2590 : (image.code[2590]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x18)) := by rw [root_getElem?_eq 2590 (by unfold codeLen; omega)]; rfl
theorem dec_2591 : (image.code[2591]?).bind decodeInstruction = some (.base (.ADD .x11 .x23 .x28)) := by rw [root_getElem?_eq 2591 (by unfold codeLen; omega)]; rfl
theorem dec_2592 : (image.code[2592]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 2592 (by unfold codeLen; omega)]; rfl
theorem dec_2593 : (image.code[2593]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2593 (by unfold codeLen; omega)]; rfl
theorem dec_2594 : (image.code[2594]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2594 (by unfold codeLen; omega)]; rfl
theorem dec_2595 : (image.code[2595]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2595 (by unfold codeLen; omega)]; rfl
theorem dec_2596 : (image.code[2596]?).bind decodeInstruction = some (.base (.JAL .x1 (2087164 : BitVec 21))) := by rw [root_getElem?_eq 2596 (by unfold codeLen; omega)]; rfl
theorem dec_2597 : (image.code[2597]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (264 : BitVec 12))) := by rw [root_getElem?_eq 2597 (by unfold codeLen; omega)]; rfl
theorem dec_2598 : (image.code[2598]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (424 : BitVec 12))) := by rw [root_getElem?_eq 2598 (by unfold codeLen; omega)]; rfl
theorem dec_2599 : (image.code[2599]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (424 : BitVec 12))) := by rw [root_getElem?_eq 2599 (by unfold codeLen; omega)]; rfl
theorem dec_2600 : (image.code[2600]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (272 : BitVec 12))) := by rw [root_getElem?_eq 2600 (by unfold codeLen; omega)]; rfl
theorem dec_2601 : (image.code[2601]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (7276 : BitVec 13))) := by rw [root_getElem?_eq 2601 (by unfold codeLen; omega)]; rfl
theorem dec_2602 : (image.code[2602]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 2602 (by unfold codeLen; omega)]; rfl
theorem dec_2603 : (image.code[2603]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x8)) := by rw [root_getElem?_eq 2603 (by unfold codeLen; omega)]; rfl
theorem dec_2604 : (image.code[2604]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x5)) := by rw [root_getElem?_eq 2604 (by unfold codeLen; omega)]; rfl
theorem dec_2605 : (image.code[2605]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x18)) := by rw [root_getElem?_eq 2605 (by unfold codeLen; omega)]; rfl
theorem dec_2606 : (image.code[2606]?).bind decodeInstruction = some (.base (.ADD .x10 .x23 .x28)) := by rw [root_getElem?_eq 2606 (by unfold codeLen; omega)]; rfl
theorem dec_2607 : (image.code[2607]?).bind decodeInstruction = some (.base (.MUL .x28 .x5 .x18)) := by rw [root_getElem?_eq 2607 (by unfold codeLen; omega)]; rfl
theorem dec_2608 : (image.code[2608]?).bind decodeInstruction = some (.base (.ADD .x11 .x23 .x28)) := by rw [root_getElem?_eq 2608 (by unfold codeLen; omega)]; rfl
theorem dec_2609 : (image.code[2609]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2609 (by unfold codeLen; omega)]; rfl
theorem dec_2610 : (image.code[2610]?).bind decodeInstruction = some (.base (.JAL .x1 (2087108 : BitVec 21))) := by rw [root_getElem?_eq 2610 (by unfold codeLen; omega)]; rfl
theorem dec_2611 : (image.code[2611]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (424 : BitVec 12))) := by rw [root_getElem?_eq 2611 (by unfold codeLen; omega)]; rfl
theorem dec_2612 : (image.code[2612]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2612 (by unfold codeLen; omega)]; rfl
theorem dec_2613 : (image.code[2613]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (424 : BitVec 12))) := by rw [root_getElem?_eq 2613 (by unfold codeLen; omega)]; rfl
theorem dec_2614 : (image.code[2614]?).bind decodeInstruction = some (.base (.JAL .x0 (2097092 : BitVec 21))) := by rw [root_getElem?_eq 2614 (by unfold codeLen; omega)]; rfl
theorem dec_2615 : (image.code[2615]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (408 : BitVec 12))) := by rw [root_getElem?_eq 2615 (by unfold codeLen; omega)]; rfl
theorem dec_2616 : (image.code[2616]?).bind decodeInstruction = some (.base (.MUL .x28 .x5 .x18)) := by rw [root_getElem?_eq 2616 (by unfold codeLen; omega)]; rfl
theorem dec_2617 : (image.code[2617]?).bind decodeInstruction = some (.base (.ADD .x10 .x23 .x28)) := by rw [root_getElem?_eq 2617 (by unfold codeLen; omega)]; rfl
theorem dec_2618 : (image.code[2618]?).bind decodeInstruction = some (.base (.ADDI .x11 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2618 (by unfold codeLen; omega)]; rfl
theorem dec_2619 : (image.code[2619]?).bind decodeInstruction = some (.base (.JAL .x1 (2087040 : BitVec 21))) := by rw [root_getElem?_eq 2619 (by unfold codeLen; omega)]; rfl
theorem dec_2620 : (image.code[2620]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (408 : BitVec 12))) := by rw [root_getElem?_eq 2620 (by unfold codeLen; omega)]; rfl
theorem dec_2621 : (image.code[2621]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2621 (by unfold codeLen; omega)]; rfl
theorem dec_2622 : (image.code[2622]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (408 : BitVec 12))) := by rw [root_getElem?_eq 2622 (by unfold codeLen; omega)]; rfl
theorem dec_2623 : (image.code[2623]?).bind decodeInstruction = some (.base (.SD .x21 .x0 (416 : BitVec 12))) := by rw [root_getElem?_eq 2623 (by unfold codeLen; omega)]; rfl
theorem dec_2624 : (image.code[2624]?).bind decodeInstruction = some (.base (.JAL .x0 (2095104 : BitVec 21))) := by rw [root_getElem?_eq 2624 (by unfold codeLen; omega)]; rfl
theorem dec_2625 : (image.code[2625]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (400 : BitVec 12))) := by rw [root_getElem?_eq 2625 (by unfold codeLen; omega)]; rfl
theorem dec_2626 : (image.code[2626]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2626 (by unfold codeLen; omega)]; rfl
theorem dec_2627 : (image.code[2627]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (304 : BitVec 12))) := by rw [root_getElem?_eq 2627 (by unfold codeLen; omega)]; rfl
theorem dec_2628 : (image.code[2628]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (264 : BitVec 12))) := by rw [root_getElem?_eq 2628 (by unfold codeLen; omega)]; rfl
theorem dec_2629 : (image.code[2629]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (272 : BitVec 12))) := by rw [root_getElem?_eq 2629 (by unfold codeLen; omega)]; rfl
theorem dec_2630 : (image.code[2630]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (368 : BitVec 12))) := by rw [root_getElem?_eq 2630 (by unfold codeLen; omega)]; rfl
theorem dec_2631 : (image.code[2631]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (48 : BitVec 13))) := by rw [root_getElem?_eq 2631 (by unfold codeLen; omega)]; rfl
theorem dec_2632 : (image.code[2632]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 2632 (by unfold codeLen; omega)]; rfl
theorem dec_2633 : (image.code[2633]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x8)) := by rw [root_getElem?_eq 2633 (by unfold codeLen; omega)]; rfl
theorem dec_2634 : (image.code[2634]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x5)) := by rw [root_getElem?_eq 2634 (by unfold codeLen; omega)]; rfl
theorem dec_2635 : (image.code[2635]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x18)) := by rw [root_getElem?_eq 2635 (by unfold codeLen; omega)]; rfl
theorem dec_2636 : (image.code[2636]?).bind decodeInstruction = some (.base (.ADD .x10 .x23 .x28)) := by rw [root_getElem?_eq 2636 (by unfold codeLen; omega)]; rfl
theorem dec_2637 : (image.code[2637]?).bind decodeInstruction = some (.base (.LD .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 2637 (by unfold codeLen; omega)]; rfl
theorem dec_2638 : (image.code[2638]?).bind decodeInstruction = some (.base (.SLLI .x12 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 2638 (by unfold codeLen; omega)]; rfl
theorem dec_2639 : (image.code[2639]?).bind decodeInstruction = some (.base (.ADD .x12 .x7 .x12)) := by rw [root_getElem?_eq 2639 (by unfold codeLen; omega)]; rfl
theorem dec_2640 : (image.code[2640]?).bind decodeInstruction = some (.base (.SD .x12 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 2640 (by unfold codeLen; omega)]; rfl
theorem dec_2641 : (image.code[2641]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2641 (by unfold codeLen; omega)]; rfl
theorem dec_2642 : (image.code[2642]?).bind decodeInstruction = some (.base (.JAL .x0 (2097108 : BitVec 21))) := by rw [root_getElem?_eq 2642 (by unfold codeLen; omega)]; rfl
theorem dec_2643 : (image.code[2643]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (264 : BitVec 12))) := by rw [root_getElem?_eq 2643 (by unfold codeLen; omega)]; rfl
theorem dec_2644 : (image.code[2644]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (328 : BitVec 12))) := by rw [root_getElem?_eq 2644 (by unfold codeLen; omega)]; rfl
theorem dec_2645 : (image.code[2645]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (328 : BitVec 12))) := by rw [root_getElem?_eq 2645 (by unfold codeLen; omega)]; rfl
theorem dec_2646 : (image.code[2646]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (272 : BitVec 12))) := by rw [root_getElem?_eq 2646 (by unfold codeLen; omega)]; rfl
theorem dec_2647 : (image.code[2647]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2647 (by unfold codeLen; omega)]; rfl
theorem dec_2648 : (image.code[2648]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (276 : BitVec 13))) := by rw [root_getElem?_eq 2648 (by unfold codeLen; omega)]; rfl
theorem dec_2649 : (image.code[2649]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (368 : BitVec 12))) := by rw [root_getElem?_eq 2649 (by unfold codeLen; omega)]; rfl
theorem dec_2650 : (image.code[2650]?).bind decodeInstruction = some (.base (.SLLI .x10 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 2650 (by unfold codeLen; omega)]; rfl
theorem dec_2651 : (image.code[2651]?).bind decodeInstruction = some (.base (.ADD .x10 .x7 .x10)) := by rw [root_getElem?_eq 2651 (by unfold codeLen; omega)]; rfl
theorem dec_2652 : (image.code[2652]?).bind decodeInstruction = some (.base (.LD .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 2652 (by unfold codeLen; omega)]; rfl
theorem dec_2653 : (image.code[2653]?).bind decodeInstruction = some (.base (.ADDI .x12 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2653 (by unfold codeLen; omega)]; rfl
theorem dec_2654 : (image.code[2654]?).bind decodeInstruction = some (.base (.SLLI .x12 .x12 (3 : BitVec 6))) := by rw [root_getElem?_eq 2654 (by unfold codeLen; omega)]; rfl
theorem dec_2655 : (image.code[2655]?).bind decodeInstruction = some (.base (.ADD .x12 .x7 .x12)) := by rw [root_getElem?_eq 2655 (by unfold codeLen; omega)]; rfl
theorem dec_2656 : (image.code[2656]?).bind decodeInstruction = some (.base (.LD .x13 .x12 (0 : BitVec 12))) := by rw [root_getElem?_eq 2656 (by unfold codeLen; omega)]; rfl
theorem dec_2657 : (image.code[2657]?).bind decodeInstruction = some (.base (.MUL .x14 .x5 .x27)) := by rw [root_getElem?_eq 2657 (by unfold codeLen; omega)]; rfl
theorem dec_2658 : (image.code[2658]?).bind decodeInstruction = some (.base (.ADD .x14 .x19 .x14)) := by rw [root_getElem?_eq 2658 (by unfold codeLen; omega)]; rfl
theorem dec_2659 : (image.code[2659]?).bind decodeInstruction = some (.base (.ADDI .x15 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2659 (by unfold codeLen; omega)]; rfl
theorem dec_2660 : (image.code[2660]?).bind decodeInstruction = some (.base (.MUL .x15 .x15 .x27)) := by rw [root_getElem?_eq 2660 (by unfold codeLen; omega)]; rfl
theorem dec_2661 : (image.code[2661]?).bind decodeInstruction = some (.base (.ADD .x15 .x19 .x15)) := by rw [root_getElem?_eq 2661 (by unfold codeLen; omega)]; rfl
theorem dec_2662 : (image.code[2662]?).bind decodeInstruction = some (.base (.BEQ .x11 .x0 (184 : BitVec 13))) := by rw [root_getElem?_eq 2662 (by unfold codeLen; omega)]; rfl
theorem dec_2663 : (image.code[2663]?).bind decodeInstruction = some (.base (.BNE .x13 .x0 (56 : BitVec 13))) := by rw [root_getElem?_eq 2663 (by unfold codeLen; omega)]; rfl
theorem dec_2664 : (image.code[2664]?).bind decodeInstruction = some (.base (.ADDI .x13 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 2664 (by unfold codeLen; omega)]; rfl
theorem dec_2665 : (image.code[2665]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2665 (by unfold codeLen; omega)]; rfl
theorem dec_2666 : (image.code[2666]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2666 (by unfold codeLen; omega)]; rfl
theorem dec_2667 : (image.code[2667]?).bind decodeInstruction = some (.base (.BGE .x29 .x8 (164 : BitVec 13))) := by rw [root_getElem?_eq 2667 (by unfold codeLen; omega)]; rfl
theorem dec_2668 : (image.code[2668]?).bind decodeInstruction = some (.base (.SLLI .x30 .x29 (3 : BitVec 6))) := by rw [root_getElem?_eq 2668 (by unfold codeLen; omega)]; rfl
theorem dec_2669 : (image.code[2669]?).bind decodeInstruction = some (.base (.ADD .x16 .x14 .x30)) := by rw [root_getElem?_eq 2669 (by unfold codeLen; omega)]; rfl
theorem dec_2670 : (image.code[2670]?).bind decodeInstruction = some (.base (.ADD .x17 .x15 .x30)) := by rw [root_getElem?_eq 2670 (by unfold codeLen; omega)]; rfl
theorem dec_2671 : (image.code[2671]?).bind decodeInstruction = some (.base (.LD .x28 .x16 (0 : BitVec 12))) := by rw [root_getElem?_eq 2671 (by unfold codeLen; omega)]; rfl
theorem dec_2672 : (image.code[2672]?).bind decodeInstruction = some (.base (.LD .x31 .x17 (0 : BitVec 12))) := by rw [root_getElem?_eq 2672 (by unfold codeLen; omega)]; rfl
theorem dec_2673 : (image.code[2673]?).bind decodeInstruction = some (.base (.SD .x16 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 2673 (by unfold codeLen; omega)]; rfl
theorem dec_2674 : (image.code[2674]?).bind decodeInstruction = some (.base (.SD .x17 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 2674 (by unfold codeLen; omega)]; rfl
theorem dec_2675 : (image.code[2675]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (1 : BitVec 12))) := by rw [root_getElem?_eq 2675 (by unfold codeLen; omega)]; rfl
theorem dec_2676 : (image.code[2676]?).bind decodeInstruction = some (.base (.JAL .x0 (2097116 : BitVec 21))) := by rw [root_getElem?_eq 2676 (by unfold codeLen; omega)]; rfl
theorem dec_2677 : (image.code[2677]?).bind decodeInstruction = some (.base (.DIV .x16 .x11 .x13)) := by rw [root_getElem?_eq 2677 (by unfold codeLen; omega)]; rfl
theorem dec_2678 : (image.code[2678]?).bind decodeInstruction = some (.base (.MUL .x17 .x16 .x13)) := by rw [root_getElem?_eq 2678 (by unfold codeLen; omega)]; rfl
theorem dec_2679 : (image.code[2679]?).bind decodeInstruction = some (.base (.SUB .x11 .x11 .x17)) := by rw [root_getElem?_eq 2679 (by unfold codeLen; omega)]; rfl
theorem dec_2680 : (image.code[2680]?).bind decodeInstruction = some (.base (.BEQ .x16 .x0 (52 : BitVec 13))) := by rw [root_getElem?_eq 2680 (by unfold codeLen; omega)]; rfl
theorem dec_2681 : (image.code[2681]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2681 (by unfold codeLen; omega)]; rfl
theorem dec_2682 : (image.code[2682]?).bind decodeInstruction = some (.base (.BGE .x29 .x8 (44 : BitVec 13))) := by rw [root_getElem?_eq 2682 (by unfold codeLen; omega)]; rfl
theorem dec_2683 : (image.code[2683]?).bind decodeInstruction = some (.base (.SLLI .x30 .x29 (3 : BitVec 6))) := by rw [root_getElem?_eq 2683 (by unfold codeLen; omega)]; rfl
theorem dec_2684 : (image.code[2684]?).bind decodeInstruction = some (.base (.ADD .x17 .x14 .x30)) := by rw [root_getElem?_eq 2684 (by unfold codeLen; omega)]; rfl
theorem dec_2685 : (image.code[2685]?).bind decodeInstruction = some (.base (.LD .x28 .x17 (0 : BitVec 12))) := by rw [root_getElem?_eq 2685 (by unfold codeLen; omega)]; rfl
theorem dec_2686 : (image.code[2686]?).bind decodeInstruction = some (.base (.ADD .x31 .x15 .x30)) := by rw [root_getElem?_eq 2686 (by unfold codeLen; omega)]; rfl
theorem dec_2687 : (image.code[2687]?).bind decodeInstruction = some (.base (.LD .x31 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 2687 (by unfold codeLen; omega)]; rfl
theorem dec_2688 : (image.code[2688]?).bind decodeInstruction = some (.base (.MUL .x31 .x16 .x31)) := by rw [root_getElem?_eq 2688 (by unfold codeLen; omega)]; rfl
theorem dec_2689 : (image.code[2689]?).bind decodeInstruction = some (.base (.SUB .x28 .x28 .x31)) := by rw [root_getElem?_eq 2689 (by unfold codeLen; omega)]; rfl
theorem dec_2690 : (image.code[2690]?).bind decodeInstruction = some (.base (.SD .x17 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 2690 (by unfold codeLen; omega)]; rfl
theorem dec_2691 : (image.code[2691]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (1 : BitVec 12))) := by rw [root_getElem?_eq 2691 (by unfold codeLen; omega)]; rfl
theorem dec_2692 : (image.code[2692]?).bind decodeInstruction = some (.base (.JAL .x0 (2097112 : BitVec 21))) := by rw [root_getElem?_eq 2692 (by unfold codeLen; omega)]; rfl
theorem dec_2693 : (image.code[2693]?).bind decodeInstruction = some (.base (.BEQ .x11 .x0 (60 : BitVec 13))) := by rw [root_getElem?_eq 2693 (by unfold codeLen; omega)]; rfl
theorem dec_2694 : (image.code[2694]?).bind decodeInstruction = some (.base (.ADDI .x16 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 2694 (by unfold codeLen; omega)]; rfl
theorem dec_2695 : (image.code[2695]?).bind decodeInstruction = some (.base (.ADDI .x11 .x13 (0 : BitVec 12))) := by rw [root_getElem?_eq 2695 (by unfold codeLen; omega)]; rfl
theorem dec_2696 : (image.code[2696]?).bind decodeInstruction = some (.base (.ADDI .x13 .x16 (0 : BitVec 12))) := by rw [root_getElem?_eq 2696 (by unfold codeLen; omega)]; rfl
theorem dec_2697 : (image.code[2697]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2697 (by unfold codeLen; omega)]; rfl
theorem dec_2698 : (image.code[2698]?).bind decodeInstruction = some (.base (.BGE .x29 .x8 (8048 : BitVec 13))) := by rw [root_getElem?_eq 2698 (by unfold codeLen; omega)]; rfl
theorem dec_2699 : (image.code[2699]?).bind decodeInstruction = some (.base (.SLLI .x30 .x29 (3 : BitVec 6))) := by rw [root_getElem?_eq 2699 (by unfold codeLen; omega)]; rfl
theorem dec_2700 : (image.code[2700]?).bind decodeInstruction = some (.base (.ADD .x16 .x14 .x30)) := by rw [root_getElem?_eq 2700 (by unfold codeLen; omega)]; rfl
theorem dec_2701 : (image.code[2701]?).bind decodeInstruction = some (.base (.ADD .x17 .x15 .x30)) := by rw [root_getElem?_eq 2701 (by unfold codeLen; omega)]; rfl
theorem dec_2702 : (image.code[2702]?).bind decodeInstruction = some (.base (.LD .x28 .x16 (0 : BitVec 12))) := by rw [root_getElem?_eq 2702 (by unfold codeLen; omega)]; rfl
theorem dec_2703 : (image.code[2703]?).bind decodeInstruction = some (.base (.LD .x31 .x17 (0 : BitVec 12))) := by rw [root_getElem?_eq 2703 (by unfold codeLen; omega)]; rfl
theorem dec_2704 : (image.code[2704]?).bind decodeInstruction = some (.base (.SD .x16 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 2704 (by unfold codeLen; omega)]; rfl
theorem dec_2705 : (image.code[2705]?).bind decodeInstruction = some (.base (.SD .x17 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 2705 (by unfold codeLen; omega)]; rfl
theorem dec_2706 : (image.code[2706]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (1 : BitVec 12))) := by rw [root_getElem?_eq 2706 (by unfold codeLen; omega)]; rfl
theorem dec_2707 : (image.code[2707]?).bind decodeInstruction = some (.base (.JAL .x0 (2097116 : BitVec 21))) := by rw [root_getElem?_eq 2707 (by unfold codeLen; omega)]; rfl
theorem dec_2708 : (image.code[2708]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (328 : BitVec 12))) := by rw [root_getElem?_eq 2708 (by unfold codeLen; omega)]; rfl
theorem dec_2709 : (image.code[2709]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (368 : BitVec 12))) := by rw [root_getElem?_eq 2709 (by unfold codeLen; omega)]; rfl
theorem dec_2710 : (image.code[2710]?).bind decodeInstruction = some (.base (.ADDI .x12 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2710 (by unfold codeLen; omega)]; rfl
theorem dec_2711 : (image.code[2711]?).bind decodeInstruction = some (.base (.SLLI .x12 .x12 (3 : BitVec 6))) := by rw [root_getElem?_eq 2711 (by unfold codeLen; omega)]; rfl
theorem dec_2712 : (image.code[2712]?).bind decodeInstruction = some (.base (.ADD .x12 .x7 .x12)) := by rw [root_getElem?_eq 2712 (by unfold codeLen; omega)]; rfl
theorem dec_2713 : (image.code[2713]?).bind decodeInstruction = some (.base (.SD .x12 .x13 (0 : BitVec 12))) := by rw [root_getElem?_eq 2713 (by unfold codeLen; omega)]; rfl
theorem dec_2714 : (image.code[2714]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2714 (by unfold codeLen; omega)]; rfl
theorem dec_2715 : (image.code[2715]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (328 : BitVec 12))) := by rw [root_getElem?_eq 2715 (by unfold codeLen; omega)]; rfl
theorem dec_2716 : (image.code[2716]?).bind decodeInstruction = some (.base (.JAL .x0 (2096868 : BitVec 21))) := by rw [root_getElem?_eq 2716 (by unfold codeLen; omega)]; rfl
theorem dec_2717 : (image.code[2717]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (304 : BitVec 12))) := by rw [root_getElem?_eq 2717 (by unfold codeLen; omega)]; rfl
theorem dec_2718 : (image.code[2718]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2718 (by unfold codeLen; omega)]; rfl
theorem dec_2719 : (image.code[2719]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (256 : BitVec 12))) := by rw [root_getElem?_eq 2719 (by unfold codeLen; omega)]; rfl
theorem dec_2720 : (image.code[2720]?).bind decodeInstruction = some (.base (.ADDI .x5 .x8 (1 : BitVec 12))) := by rw [root_getElem?_eq 2720 (by unfold codeLen; omega)]; rfl
theorem dec_2721 : (image.code[2721]?).bind decodeInstruction = some (.base (.MUL .x5 .x8 .x5)) := by rw [root_getElem?_eq 2721 (by unfold codeLen; omega)]; rfl
theorem dec_2722 : (image.code[2722]?).bind decodeInstruction = some (.base (.SRLI .x5 .x5 (1 : BitVec 6))) := by rw [root_getElem?_eq 2722 (by unfold codeLen; omega)]; rfl
theorem dec_2723 : (image.code[2723]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 2723 (by unfold codeLen; omega)]; rfl
theorem dec_2724 : (image.code[2724]?).bind decodeInstruction = some (.base (.ADD .x5 .x24 .x5)) := by rw [root_getElem?_eq 2724 (by unfold codeLen; omega)]; rfl
theorem dec_2725 : (image.code[2725]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (280 : BitVec 12))) := by rw [root_getElem?_eq 2725 (by unfold codeLen; omega)]; rfl
theorem dec_2726 : (image.code[2726]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (136 : BitVec 12))) := by rw [root_getElem?_eq 2726 (by unfold codeLen; omega)]; rfl
theorem dec_2727 : (image.code[2727]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2727 (by unfold codeLen; omega)]; rfl
theorem dec_2728 : (image.code[2728]?).bind decodeInstruction = some (.base (.ADD .x6 .x5 .x6)) := by rw [root_getElem?_eq 2728 (by unfold codeLen; omega)]; rfl
theorem dec_2729 : (image.code[2729]?).bind decodeInstruction = some (.base (.SD .x21 .x6 (368 : BitVec 12))) := by rw [root_getElem?_eq 2729 (by unfold codeLen; omega)]; rfl
theorem dec_2730 : (image.code[2730]?).bind decodeInstruction = some (.base (.SLTI .x5 .x8 (29 : BitVec 12))) := by rw [root_getElem?_eq 2730 (by unfold codeLen; omega)]; rfl
theorem dec_2731 : (image.code[2731]?).bind decodeInstruction = some (.base (.BEQ .x5 .x0 (56 : BitVec 13))) := by rw [root_getElem?_eq 2731 (by unfold codeLen; omega)]; rfl
theorem dec_2732 : (image.code[2732]?).bind decodeInstruction = some (.base (.SD .x21 .x0 (264 : BitVec 12))) := by rw [root_getElem?_eq 2732 (by unfold codeLen; omega)]; rfl
theorem dec_2733 : (image.code[2733]?).bind decodeInstruction = some (.base (.SD .x21 .x8 (272 : BitVec 12))) := by rw [root_getElem?_eq 2733 (by unfold codeLen; omega)]; rfl
theorem dec_2734 : (image.code[2734]?).bind decodeInstruction = some (.base (.JAL .x1 (2090460 : BitVec 21))) := by rw [root_getElem?_eq 2734 (by unfold codeLen; omega)]; rfl
theorem dec_2735 : (image.code[2735]?).bind decodeInstruction = some (.base (.ADDI .x5 .x8 (0 : BitVec 12))) := by rw [root_getElem?_eq 2735 (by unfold codeLen; omega)]; rfl
theorem dec_2736 : (image.code[2736]?).bind decodeInstruction = some (.base (.SLTI .x6 .x8 (17 : BitVec 12))) := by rw [root_getElem?_eq 2736 (by unfold codeLen; omega)]; rfl
theorem dec_2737 : (image.code[2737]?).bind decodeInstruction = some (.base (.BNE .x6 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 2737 (by unfold codeLen; omega)]; rfl
theorem dec_2738 : (image.code[2738]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 2738 (by unfold codeLen; omega)]; rfl
theorem dec_2739 : (image.code[2739]?).bind decodeInstruction = some (.base (.SD .x21 .x0 (264 : BitVec 12))) := by rw [root_getElem?_eq 2739 (by unfold codeLen; omega)]; rfl
theorem dec_2740 : (image.code[2740]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (272 : BitVec 12))) := by rw [root_getElem?_eq 2740 (by unfold codeLen; omega)]; rfl
theorem dec_2741 : (image.code[2741]?).bind decodeInstruction = some (.base (.JAL .x1 (2089280 : BitVec 21))) := by rw [root_getElem?_eq 2741 (by unfold codeLen; omega)]; rfl
theorem dec_2742 : (image.code[2742]?).bind decodeInstruction = some (.base (.JAL .x1 (2091020 : BitVec 21))) := by rw [root_getElem?_eq 2742 (by unfold codeLen; omega)]; rfl
theorem dec_2743 : (image.code[2743]?).bind decodeInstruction = some (.base (.JAL .x1 (2093432 : BitVec 21))) := by rw [root_getElem?_eq 2743 (by unfold codeLen; omega)]; rfl
theorem dec_2744 : (image.code[2744]?).bind decodeInstruction = some (.base (.JAL .x0 (176 : BitVec 21))) := by rw [root_getElem?_eq 2744 (by unfold codeLen; omega)]; rfl
theorem dec_2745 : (image.code[2745]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (3072 : BitVec 12))) := by rw [root_getElem?_eq 2745 (by unfold codeLen; omega)]; rfl
theorem dec_2746 : (image.code[2746]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4067 : BitVec 12))) := by rw [root_getElem?_eq 2746 (by unfold codeLen; omega)]; rfl
theorem dec_2747 : (image.code[2747]?).bind decodeInstruction = some (.base (.SLLI .x6 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 2747 (by unfold codeLen; omega)]; rfl
theorem dec_2748 : (image.code[2748]?).bind decodeInstruction = some (.base (.ADD .x6 .x5 .x6)) := by rw [root_getElem?_eq 2748 (by unfold codeLen; omega)]; rfl
theorem dec_2749 : (image.code[2749]?).bind decodeInstruction = some (.base (.LD .x7 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 2749 (by unfold codeLen; omega)]; rfl
theorem dec_2750 : (image.code[2750]?).bind decodeInstruction = some (.base (.SRLI .x10 .x7 (16 : BitVec 6))) := by rw [root_getElem?_eq 2750 (by unfold codeLen; omega)]; rfl
theorem dec_2751 : (image.code[2751]?).bind decodeInstruction = some (.base (.SLLI .x10 .x10 (3 : BitVec 6))) := by rw [root_getElem?_eq 2751 (by unfold codeLen; omega)]; rfl
theorem dec_2752 : (image.code[2752]?).bind decodeInstruction = some (.base (.ADD .x10 .x5 .x10)) := by rw [root_getElem?_eq 2752 (by unfold codeLen; omega)]; rfl
theorem dec_2753 : (image.code[2753]?).bind decodeInstruction = some (.base (.ANDI .x11 .x7 (255 : BitVec 12))) := by rw [root_getElem?_eq 2753 (by unfold codeLen; omega)]; rfl
theorem dec_2754 : (image.code[2754]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (288 : BitVec 12))) := by rw [root_getElem?_eq 2754 (by unfold codeLen; omega)]; rfl
theorem dec_2755 : (image.code[2755]?).bind decodeInstruction = some (.base (.SD .x21 .x11 (296 : BitVec 12))) := by rw [root_getElem?_eq 2755 (by unfold codeLen; omega)]; rfl
theorem dec_2756 : (image.code[2756]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (296 : BitVec 12))) := by rw [root_getElem?_eq 2756 (by unfold codeLen; omega)]; rfl
theorem dec_2757 : (image.code[2757]?).bind decodeInstruction = some (.base (.BEQ .x5 .x0 (124 : BitVec 13))) := by rw [root_getElem?_eq 2757 (by unfold codeLen; omega)]; rfl
theorem dec_2758 : (image.code[2758]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (288 : BitVec 12))) := by rw [root_getElem?_eq 2758 (by unfold codeLen; omega)]; rfl
theorem dec_2759 : (image.code[2759]?).bind decodeInstruction = some (.base (.LD .x7 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 2759 (by unfold codeLen; omega)]; rfl
theorem dec_2760 : (image.code[2760]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (8 : BitVec 12))) := by rw [root_getElem?_eq 2760 (by unfold codeLen; omega)]; rfl
theorem dec_2761 : (image.code[2761]?).bind decodeInstruction = some (.base (.SD .x21 .x6 (288 : BitVec 12))) := by rw [root_getElem?_eq 2761 (by unfold codeLen; omega)]; rfl
theorem dec_2762 : (image.code[2762]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2762 (by unfold codeLen; omega)]; rfl
theorem dec_2763 : (image.code[2763]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (296 : BitVec 12))) := by rw [root_getElem?_eq 2763 (by unfold codeLen; omega)]; rfl
theorem dec_2764 : (image.code[2764]?).bind decodeInstruction = some (.base (.ANDI .x10 .x7 (255 : BitVec 12))) := by rw [root_getElem?_eq 2764 (by unfold codeLen; omega)]; rfl
theorem dec_2765 : (image.code[2765]?).bind decodeInstruction = some (.base (.SRLI .x11 .x7 (8 : BitVec 6))) := by rw [root_getElem?_eq 2765 (by unfold codeLen; omega)]; rfl
theorem dec_2766 : (image.code[2766]?).bind decodeInstruction = some (.base (.ANDI .x11 .x11 (255 : BitVec 12))) := by rw [root_getElem?_eq 2766 (by unfold codeLen; omega)]; rfl
theorem dec_2767 : (image.code[2767]?).bind decodeInstruction = some (.base (.SRLI .x12 .x7 (16 : BitVec 6))) := by rw [root_getElem?_eq 2767 (by unfold codeLen; omega)]; rfl
theorem dec_2768 : (image.code[2768]?).bind decodeInstruction = some (.base (.SD .x21 .x11 (264 : BitVec 12))) := by rw [root_getElem?_eq 2768 (by unfold codeLen; omega)]; rfl
theorem dec_2769 : (image.code[2769]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (272 : BitVec 12))) := by rw [root_getElem?_eq 2769 (by unfold codeLen; omega)]; rfl
theorem dec_2770 : (image.code[2770]?).bind decodeInstruction = some (.base (.BEQ .x12 .x0 (32 : BitVec 13))) := by rw [root_getElem?_eq 2770 (by unfold codeLen; omega)]; rfl
theorem dec_2771 : (image.code[2771]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 2771 (by unfold codeLen; omega)]; rfl
theorem dec_2772 : (image.code[2772]?).bind decodeInstruction = some (.base (.BEQ .x12 .x13 (32 : BitVec 13))) := by rw [root_getElem?_eq 2772 (by unfold codeLen; omega)]; rfl
theorem dec_2773 : (image.code[2773]?).bind decodeInstruction = some (.base (.JAL .x1 (2089152 : BitVec 21))) := by rw [root_getElem?_eq 2773 (by unfold codeLen; omega)]; rfl
theorem dec_2774 : (image.code[2774]?).bind decodeInstruction = some (.base (.JAL .x1 (2093676 : BitVec 21))) := by rw [root_getElem?_eq 2774 (by unfold codeLen; omega)]; rfl
theorem dec_2775 : (image.code[2775]?).bind decodeInstruction = some (.base (.JAL .x1 (2094204 : BitVec 21))) := by rw [root_getElem?_eq 2775 (by unfold codeLen; omega)]; rfl
theorem dec_2776 : (image.code[2776]?).bind decodeInstruction = some (.base (.JAL .x1 (2096556 : BitVec 21))) := by rw [root_getElem?_eq 2776 (by unfold codeLen; omega)]; rfl
theorem dec_2777 : (image.code[2777]?).bind decodeInstruction = some (.base (.JAL .x0 (2097068 : BitVec 21))) := by rw [root_getElem?_eq 2777 (by unfold codeLen; omega)]; rfl
theorem dec_2778 : (image.code[2778]?).bind decodeInstruction = some (.base (.JAL .x1 (2090284 : BitVec 21))) := by rw [root_getElem?_eq 2778 (by unfold codeLen; omega)]; rfl
theorem dec_2779 : (image.code[2779]?).bind decodeInstruction = some (.base (.JAL .x0 (2097060 : BitVec 21))) := by rw [root_getElem?_eq 2779 (by unfold codeLen; omega)]; rfl
theorem dec_2780 : (image.code[2780]?).bind decodeInstruction = some (.base (.JAL .x1 (2089124 : BitVec 21))) := by rw [root_getElem?_eq 2780 (by unfold codeLen; omega)]; rfl
theorem dec_2781 : (image.code[2781]?).bind decodeInstruction = some (.base (.JAL .x1 (2090864 : BitVec 21))) := by rw [root_getElem?_eq 2781 (by unfold codeLen; omega)]; rfl
theorem dec_2782 : (image.code[2782]?).bind decodeInstruction = some (.base (.JAL .x1 (2093276 : BitVec 21))) := by rw [root_getElem?_eq 2782 (by unfold codeLen; omega)]; rfl
theorem dec_2783 : (image.code[2783]?).bind decodeInstruction = some (.base (.JAL .x1 (2089112 : BitVec 21))) := by rw [root_getElem?_eq 2783 (by unfold codeLen; omega)]; rfl
theorem dec_2784 : (image.code[2784]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (264 : BitVec 12))) := by rw [root_getElem?_eq 2784 (by unfold codeLen; omega)]; rfl
theorem dec_2785 : (image.code[2785]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (384 : BitVec 12))) := by rw [root_getElem?_eq 2785 (by unfold codeLen; omega)]; rfl
theorem dec_2786 : (image.code[2786]?).bind decodeInstruction = some (.base (.JAL .x1 (2090016 : BitVec 21))) := by rw [root_getElem?_eq 2786 (by unfold codeLen; omega)]; rfl
theorem dec_2787 : (image.code[2787]?).bind decodeInstruction = some (.base (.JAL .x0 (2097028 : BitVec 21))) := by rw [root_getElem?_eq 2787 (by unfold codeLen; omega)]; rfl
theorem dec_2788 : (image.code[2788]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (256 : BitVec 12))) := by rw [root_getElem?_eq 2788 (by unfold codeLen; omega)]; rfl
theorem dec_2789 : (image.code[2789]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2789 (by unfold codeLen; omega)]; rfl
theorem dec_2790 : (image.code[2790]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (432 : BitVec 12))) := by rw [root_getElem?_eq 2790 (by unfold codeLen; omega)]; rfl
theorem dec_2791 : (image.code[2791]?).bind decodeInstruction = some (.base (.BNE .x10 .x0 (56 : BitVec 13))) := by rw [root_getElem?_eq 2791 (by unfold codeLen; omega)]; rfl
theorem dec_2792 : (image.code[2792]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (408 : BitVec 12))) := by rw [root_getElem?_eq 2792 (by unfold codeLen; omega)]; rfl
theorem dec_2793 : (image.code[2793]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2793 (by unfold codeLen; omega)]; rfl
theorem dec_2794 : (image.code[2794]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 2794 (by unfold codeLen; omega)]; rfl
theorem dec_2795 : (image.code[2795]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x8)) := by rw [root_getElem?_eq 2795 (by unfold codeLen; omega)]; rfl
theorem dec_2796 : (image.code[2796]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x5)) := by rw [root_getElem?_eq 2796 (by unfold codeLen; omega)]; rfl
theorem dec_2797 : (image.code[2797]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x18)) := by rw [root_getElem?_eq 2797 (by unfold codeLen; omega)]; rfl
theorem dec_2798 : (image.code[2798]?).bind decodeInstruction = some (.base (.ADD .x6 .x23 .x28)) := by rw [root_getElem?_eq 2798 (by unfold codeLen; omega)]; rfl
theorem dec_2799 : (image.code[2799]?).bind decodeInstruction = some (.base (.SD .x21 .x6 (448 : BitVec 12))) := by rw [root_getElem?_eq 2799 (by unfold codeLen; omega)]; rfl
theorem dec_2800 : (image.code[2800]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (44 : BitVec 12))) := by rw [root_getElem?_eq 2800 (by unfold codeLen; omega)]; rfl
theorem dec_2801 : (image.code[2801]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2801 (by unfold codeLen; omega)]; rfl
theorem dec_2802 : (image.code[2802]?).bind decodeInstruction = some (.base (.ADD .x6 .x22 .x6)) := by rw [root_getElem?_eq 2802 (by unfold codeLen; omega)]; rfl
theorem dec_2803 : (image.code[2803]?).bind decodeInstruction = some (.base (.SD .x21 .x6 (440 : BitVec 12))) := by rw [root_getElem?_eq 2803 (by unfold codeLen; omega)]; rfl
theorem dec_2804 : (image.code[2804]?).bind decodeInstruction = some (.base (.JAL .x0 (64 : BitVec 21))) := by rw [root_getElem?_eq 2804 (by unfold codeLen; omega)]; rfl
theorem dec_2805 : (image.code[2805]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (408 : BitVec 12))) := by rw [root_getElem?_eq 2805 (by unfold codeLen; omega)]; rfl
theorem dec_2806 : (image.code[2806]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 2806 (by unfold codeLen; omega)]; rfl
theorem dec_2807 : (image.code[2807]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x8)) := by rw [root_getElem?_eq 2807 (by unfold codeLen; omega)]; rfl
theorem dec_2808 : (image.code[2808]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x5)) := by rw [root_getElem?_eq 2808 (by unfold codeLen; omega)]; rfl
theorem dec_2809 : (image.code[2809]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x18)) := by rw [root_getElem?_eq 2809 (by unfold codeLen; omega)]; rfl
theorem dec_2810 : (image.code[2810]?).bind decodeInstruction = some (.base (.ADD .x6 .x23 .x28)) := by rw [root_getElem?_eq 2810 (by unfold codeLen; omega)]; rfl
theorem dec_2811 : (image.code[2811]?).bind decodeInstruction = some (.base (.SD .x21 .x6 (448 : BitVec 12))) := by rw [root_getElem?_eq 2811 (by unfold codeLen; omega)]; rfl
theorem dec_2812 : (image.code[2812]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (408 : BitVec 12))) := by rw [root_getElem?_eq 2812 (by unfold codeLen; omega)]; rfl
theorem dec_2813 : (image.code[2813]?).bind decodeInstruction = some (.base (.ADDI .x28 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2813 (by unfold codeLen; omega)]; rfl
theorem dec_2814 : (image.code[2814]?).bind decodeInstruction = some (.base (.MUL .x28 .x5 .x28)) := by rw [root_getElem?_eq 2814 (by unfold codeLen; omega)]; rfl
theorem dec_2815 : (image.code[2815]?).bind decodeInstruction = some (.base (.SRLI .x28 .x28 (1 : BitVec 6))) := by rw [root_getElem?_eq 2815 (by unfold codeLen; omega)]; rfl
theorem dec_2816 : (image.code[2816]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x5)) := by rw [root_getElem?_eq 2816 (by unfold codeLen; omega)]; rfl
theorem dec_2817 : (image.code[2817]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x18)) := by rw [root_getElem?_eq 2817 (by unfold codeLen; omega)]; rfl
theorem dec_2818 : (image.code[2818]?).bind decodeInstruction = some (.base (.ADD .x6 .x24 .x28)) := by rw [root_getElem?_eq 2818 (by unfold codeLen; omega)]; rfl
theorem dec_2819 : (image.code[2819]?).bind decodeInstruction = some (.base (.SD .x21 .x6 (440 : BitVec 12))) := by rw [root_getElem?_eq 2819 (by unfold codeLen; omega)]; rfl
theorem dec_2820 : (image.code[2820]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 2820 (by unfold codeLen; omega)]; rfl
theorem dec_2821 : (image.code[2821]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2821 (by unfold codeLen; omega)]; rfl
theorem dec_2822 : (image.code[2822]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2822 (by unfold codeLen; omega)]; rfl
theorem dec_2823 : (image.code[2823]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 2823 (by unfold codeLen; omega)]; rfl
theorem dec_2824 : (image.code[2824]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 2824 (by unfold codeLen; omega)]; rfl
theorem dec_2825 : (image.code[2825]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 2825 (by unfold codeLen; omega)]; rfl
theorem dec_2826 : (image.code[2826]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (33 : BitVec 12))) := by rw [root_getElem?_eq 2826 (by unfold codeLen; omega)]; rfl
theorem dec_2827 : (image.code[2827]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 2827 (by unfold codeLen; omega)]; rfl
theorem dec_2828 : (image.code[2828]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 2828 (by unfold codeLen; omega)]; rfl
theorem dec_2829 : (image.code[2829]?).bind decodeInstruction = some (.base (.LD .x13 .x21 (312 : BitVec 12))) := by rw [root_getElem?_eq 2829 (by unfold codeLen; omega)]; rfl
theorem dec_2830 : (image.code[2830]?).bind decodeInstruction = some (.base (.JAL .x1 (2087544 : BitVec 21))) := by rw [root_getElem?_eq 2830 (by unfold codeLen; omega)]; rfl
theorem dec_2831 : (image.code[2831]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (24 : BitVec 12))) := by rw [root_getElem?_eq 2831 (by unfold codeLen; omega)]; rfl
theorem dec_2832 : (image.code[2832]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2832 (by unfold codeLen; omega)]; rfl
theorem dec_2833 : (image.code[2833]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2833 (by unfold codeLen; omega)]; rfl
theorem dec_2834 : (image.code[2834]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 2834 (by unfold codeLen; omega)]; rfl
theorem dec_2835 : (image.code[2835]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 2835 (by unfold codeLen; omega)]; rfl
theorem dec_2836 : (image.code[2836]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 2836 (by unfold codeLen; omega)]; rfl
theorem dec_2837 : (image.code[2837]?).bind decodeInstruction = some (.base (.LD .x12 .x21 (448 : BitVec 12))) := by rw [root_getElem?_eq 2837 (by unfold codeLen; omega)]; rfl
theorem dec_2838 : (image.code[2838]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2838 (by unfold codeLen; omega)]; rfl
theorem dec_2839 : (image.code[2839]?).bind decodeInstruction = some (.base (.JAL .x1 (2086400 : BitVec 21))) := by rw [root_getElem?_eq 2839 (by unfold codeLen; omega)]; rfl
theorem dec_2840 : (image.code[2840]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (20 : BitVec 12))) := by rw [root_getElem?_eq 2840 (by unfold codeLen; omega)]; rfl
theorem dec_2841 : (image.code[2841]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2841 (by unfold codeLen; omega)]; rfl
theorem dec_2842 : (image.code[2842]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2842 (by unfold codeLen; omega)]; rfl
theorem dec_2843 : (image.code[2843]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (24 : BitVec 12))) := by rw [root_getElem?_eq 2843 (by unfold codeLen; omega)]; rfl
theorem dec_2844 : (image.code[2844]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 2844 (by unfold codeLen; omega)]; rfl
theorem dec_2845 : (image.code[2845]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 2845 (by unfold codeLen; omega)]; rfl
theorem dec_2846 : (image.code[2846]?).bind decodeInstruction = some (.base (.LD .x12 .x21 (440 : BitVec 12))) := by rw [root_getElem?_eq 2846 (by unfold codeLen; omega)]; rfl
theorem dec_2847 : (image.code[2847]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2847 (by unfold codeLen; omega)]; rfl
theorem dec_2848 : (image.code[2848]?).bind decodeInstruction = some (.base (.JAL .x1 (2086836 : BitVec 21))) := by rw [root_getElem?_eq 2848 (by unfold codeLen; omega)]; rfl
theorem dec_2849 : (image.code[2849]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 2849 (by unfold codeLen; omega)]; rfl
theorem dec_2850 : (image.code[2850]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 2850 (by unfold codeLen; omega)]; rfl
theorem dec_2851 : (image.code[2851]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 2851 (by unfold codeLen; omega)]; rfl
theorem dec_2852 : (image.code[2852]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 2852 (by unfold codeLen; omega)]; rfl
theorem dec_2853 : (image.code[2853]?).bind decodeInstruction = some (.base (.LD .x12 .x21 (440 : BitVec 12))) := by rw [root_getElem?_eq 2853 (by unfold codeLen; omega)]; rfl
theorem dec_2854 : (image.code[2854]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2854 (by unfold codeLen; omega)]; rfl
theorem dec_2855 : (image.code[2855]?).bind decodeInstruction = some (.base (.JAL .x1 (2086808 : BitVec 21))) := by rw [root_getElem?_eq 2855 (by unfold codeLen; omega)]; rfl
theorem dec_2856 : (image.code[2856]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 2856 (by unfold codeLen; omega)]; rfl
theorem dec_2857 : (image.code[2857]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2857 (by unfold codeLen; omega)]; rfl
theorem dec_2858 : (image.code[2858]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2858 (by unfold codeLen; omega)]; rfl
theorem dec_2859 : (image.code[2859]?).bind decodeInstruction = some (.base (.ADDI .x11 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 2859 (by unfold codeLen; omega)]; rfl
theorem dec_2860 : (image.code[2860]?).bind decodeInstruction = some (.base (.LD .x12 .x21 (312 : BitVec 12))) := by rw [root_getElem?_eq 2860 (by unfold codeLen; omega)]; rfl
theorem dec_2861 : (image.code[2861]?).bind decodeInstruction = some (.base (.JAL .x1 (2087608 : BitVec 21))) := by rw [root_getElem?_eq 2861 (by unfold codeLen; omega)]; rfl
theorem dec_2862 : (image.code[2862]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (20 : BitVec 12))) := by rw [root_getElem?_eq 2862 (by unfold codeLen; omega)]; rfl
theorem dec_2863 : (image.code[2863]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2863 (by unfold codeLen; omega)]; rfl
theorem dec_2864 : (image.code[2864]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2864 (by unfold codeLen; omega)]; rfl
theorem dec_2865 : (image.code[2865]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 2865 (by unfold codeLen; omega)]; rfl
theorem dec_2866 : (image.code[2866]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 2866 (by unfold codeLen; omega)]; rfl
theorem dec_2867 : (image.code[2867]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 2867 (by unfold codeLen; omega)]; rfl
theorem dec_2868 : (image.code[2868]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 2868 (by unfold codeLen; omega)]; rfl
theorem dec_2869 : (image.code[2869]?).bind decodeInstruction = some (.base (.SLLI .x13 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 2869 (by unfold codeLen; omega)]; rfl
theorem dec_2870 : (image.code[2870]?).bind decodeInstruction = some (.base (.JAL .x1 (2086204 : BitVec 21))) := by rw [root_getElem?_eq 2870 (by unfold codeLen; omega)]; rfl
theorem dec_2871 : (image.code[2871]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (432 : BitVec 12))) := by rw [root_getElem?_eq 2871 (by unfold codeLen; omega)]; rfl
theorem dec_2872 : (image.code[2872]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2872 (by unfold codeLen; omega)]; rfl

end HermiteSVP.Gen
