import Submission.Code

/-! Decoded RV64IM instruction lemmas [500..999]. -/
namespace HermiteSVP.Gen
open Riscv RiscvZkvm.Rv64

theorem dec_500 : (image.code[500]?).bind decodeInstruction = some (.base (.BGE .x28 .x6 (36 : BitVec 13))) := by rw [root_getElem?_eq 500 (by unfold codeLen; omega)]; rfl
theorem dec_501 : (image.code[501]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 501 (by unfold codeLen; omega)]; rfl
theorem dec_502 : (image.code[502]?).bind decodeInstruction = some (.base (.ADD .x29 .x5 .x29)) := by rw [root_getElem?_eq 502 (by unfold codeLen; omega)]; rfl
theorem dec_503 : (image.code[503]?).bind decodeInstruction = some (.base (.LD .x30 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 503 (by unfold codeLen; omega)]; rfl
theorem dec_504 : (image.code[504]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x7)) := by rw [root_getElem?_eq 504 (by unfold codeLen; omega)]; rfl
theorem dec_505 : (image.code[505]?).bind decodeInstruction = some (.base (.SLTU .x7 .x31 .x7)) := by rw [root_getElem?_eq 505 (by unfold codeLen; omega)]; rfl
theorem dec_506 : (image.code[506]?).bind decodeInstruction = some (.base (.SD .x29 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 506 (by unfold codeLen; omega)]; rfl
theorem dec_507 : (image.code[507]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 507 (by unfold codeLen; omega)]; rfl
theorem dec_508 : (image.code[508]?).bind decodeInstruction = some (.base (.JAL .x0 (2097120 : BitVec 21))) := by rw [root_getElem?_eq 508 (by unfold codeLen; omega)]; rfl
theorem dec_509 : (image.code[509]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (56 : BitVec 12))) := by rw [root_getElem?_eq 509 (by unfold codeLen; omega)]; rfl
theorem dec_510 : (image.code[510]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 510 (by unfold codeLen; omega)]; rfl
theorem dec_511 : (image.code[511]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (56 : BitVec 12))) := by rw [root_getElem?_eq 511 (by unfold codeLen; omega)]; rfl
theorem dec_512 : (image.code[512]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (248 : BitVec 12))) := by rw [root_getElem?_eq 512 (by unfold codeLen; omega)]; rfl
theorem dec_513 : (image.code[513]?).bind decodeInstruction = some (.base (.ADDI .x13 .x12 (0 : BitVec 12))) := by rw [root_getElem?_eq 513 (by unfold codeLen; omega)]; rfl
theorem dec_514 : (image.code[514]?).bind decodeInstruction = some (.base (.ADDI .x12 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 514 (by unfold codeLen; omega)]; rfl
theorem dec_515 : (image.code[515]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 515 (by unfold codeLen; omega)]; rfl
theorem dec_516 : (image.code[516]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 516 (by unfold codeLen; omega)]; rfl
theorem dec_517 : (image.code[517]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 517 (by unfold codeLen; omega)]; rfl
theorem dec_518 : (image.code[518]?).bind decodeInstruction = some (.base (.JAL .x1 (2096792 : BitVec 21))) := by rw [root_getElem?_eq 518 (by unfold codeLen; omega)]; rfl
theorem dec_519 : (image.code[519]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 519 (by unfold codeLen; omega)]; rfl
theorem dec_520 : (image.code[520]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 520 (by unfold codeLen; omega)]; rfl
theorem dec_521 : (image.code[521]?).bind decodeInstruction = some (.base (.ADD .x5 .x22 .x5)) := by rw [root_getElem?_eq 521 (by unfold codeLen; omega)]; rfl
theorem dec_522 : (image.code[522]?).bind decodeInstruction = some (.base (.SLLI .x6 .x9 (3 : BitVec 6))) := by rw [root_getElem?_eq 522 (by unfold codeLen; omega)]; rfl
theorem dec_523 : (image.code[523]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 523 (by unfold codeLen; omega)]; rfl
theorem dec_524 : (image.code[524]?).bind decodeInstruction = some (.base (.LD .x5 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 524 (by unfold codeLen; omega)]; rfl
theorem dec_525 : (image.code[525]?).bind decodeInstruction = some (.base (.BGE .x5 .x0 (60 : BitVec 13))) := by rw [root_getElem?_eq 525 (by unfold codeLen; omega)]; rfl
theorem dec_526 : (image.code[526]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (248 : BitVec 12))) := by rw [root_getElem?_eq 526 (by unfold codeLen; omega)]; rfl
theorem dec_527 : (image.code[527]?).bind decodeInstruction = some (.base (.SLLI .x6 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 527 (by unfold codeLen; omega)]; rfl
theorem dec_528 : (image.code[528]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 528 (by unfold codeLen; omega)]; rfl
theorem dec_529 : (image.code[529]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 529 (by unfold codeLen; omega)]; rfl
theorem dec_530 : (image.code[530]?).bind decodeInstruction = some (.base (.BGE .x28 .x6 (40 : BitVec 13))) := by rw [root_getElem?_eq 530 (by unfold codeLen; omega)]; rfl
theorem dec_531 : (image.code[531]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 531 (by unfold codeLen; omega)]; rfl
theorem dec_532 : (image.code[532]?).bind decodeInstruction = some (.base (.ADD .x29 .x5 .x29)) := by rw [root_getElem?_eq 532 (by unfold codeLen; omega)]; rfl
theorem dec_533 : (image.code[533]?).bind decodeInstruction = some (.base (.LD .x30 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 533 (by unfold codeLen; omega)]; rfl
theorem dec_534 : (image.code[534]?).bind decodeInstruction = some (.base (.SLTU .x31 .x30 .x7)) := by rw [root_getElem?_eq 534 (by unfold codeLen; omega)]; rfl
theorem dec_535 : (image.code[535]?).bind decodeInstruction = some (.base (.SUB .x30 .x30 .x7)) := by rw [root_getElem?_eq 535 (by unfold codeLen; omega)]; rfl
theorem dec_536 : (image.code[536]?).bind decodeInstruction = some (.base (.ADDI .x7 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 536 (by unfold codeLen; omega)]; rfl
theorem dec_537 : (image.code[537]?).bind decodeInstruction = some (.base (.SD .x29 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 537 (by unfold codeLen; omega)]; rfl
theorem dec_538 : (image.code[538]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 538 (by unfold codeLen; omega)]; rfl
theorem dec_539 : (image.code[539]?).bind decodeInstruction = some (.base (.JAL .x0 (2097116 : BitVec 21))) := by rw [root_getElem?_eq 539 (by unfold codeLen; omega)]; rfl
theorem dec_540 : (image.code[540]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (56 : BitVec 12))) := by rw [root_getElem?_eq 540 (by unfold codeLen; omega)]; rfl
theorem dec_541 : (image.code[541]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 541 (by unfold codeLen; omega)]; rfl
theorem dec_542 : (image.code[542]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (56 : BitVec 12))) := by rw [root_getElem?_eq 542 (by unfold codeLen; omega)]; rfl
theorem dec_543 : (image.code[543]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (248 : BitVec 12))) := by rw [root_getElem?_eq 543 (by unfold codeLen; omega)]; rfl
theorem dec_544 : (image.code[544]?).bind decodeInstruction = some (.base (.SD .x21 .x12 (232 : BitVec 12))) := by rw [root_getElem?_eq 544 (by unfold codeLen; omega)]; rfl
theorem dec_545 : (image.code[545]?).bind decodeInstruction = some (.base (.ADDI .x5 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 545 (by unfold codeLen; omega)]; rfl
theorem dec_546 : (image.code[546]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (43 : BitVec 12))) := by rw [root_getElem?_eq 546 (by unfold codeLen; omega)]; rfl
theorem dec_547 : (image.code[547]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 547 (by unfold codeLen; omega)]; rfl
theorem dec_548 : (image.code[548]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 548 (by unfold codeLen; omega)]; rfl
theorem dec_549 : (image.code[549]?).bind decodeInstruction = some (.base (.ADDI .x11 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 549 (by unfold codeLen; omega)]; rfl
theorem dec_550 : (image.code[550]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 550 (by unfold codeLen; omega)]; rfl
theorem dec_551 : (image.code[551]?).bind decodeInstruction = some (.base (.JAL .x1 (2095344 : BitVec 21))) := by rw [root_getElem?_eq 551 (by unfold codeLen; omega)]; rfl
theorem dec_552 : (image.code[552]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (43 : BitVec 12))) := by rw [root_getElem?_eq 552 (by unfold codeLen; omega)]; rfl
theorem dec_553 : (image.code[553]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 553 (by unfold codeLen; omega)]; rfl
theorem dec_554 : (image.code[554]?).bind decodeInstruction = some (.base (.ADD .x5 .x22 .x5)) := by rw [root_getElem?_eq 554 (by unfold codeLen; omega)]; rfl
theorem dec_555 : (image.code[555]?).bind decodeInstruction = some (.base (.ADDI .x6 .x9 (4095 : BitVec 12))) := by rw [root_getElem?_eq 555 (by unfold codeLen; omega)]; rfl
theorem dec_556 : (image.code[556]?).bind decodeInstruction = some (.base (.SLLI .x6 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 556 (by unfold codeLen; omega)]; rfl
theorem dec_557 : (image.code[557]?).bind decodeInstruction = some (.base (.ADD .x6 .x5 .x6)) := by rw [root_getElem?_eq 557 (by unfold codeLen; omega)]; rfl
theorem dec_558 : (image.code[558]?).bind decodeInstruction = some (.base (.LD .x6 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 558 (by unfold codeLen; omega)]; rfl
theorem dec_559 : (image.code[559]?).bind decodeInstruction = some (.base (.SRAI .x6 .x6 (63 : BitVec 6))) := by rw [root_getElem?_eq 559 (by unfold codeLen; omega)]; rfl
theorem dec_560 : (image.code[560]?).bind decodeInstruction = some (.base (.ADDI .x7 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 560 (by unfold codeLen; omega)]; rfl
theorem dec_561 : (image.code[561]?).bind decodeInstruction = some (.base (.SLLI .x28 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 561 (by unfold codeLen; omega)]; rfl
theorem dec_562 : (image.code[562]?).bind decodeInstruction = some (.base (.BGE .x7 .x28 (24 : BitVec 13))) := by rw [root_getElem?_eq 562 (by unfold codeLen; omega)]; rfl
theorem dec_563 : (image.code[563]?).bind decodeInstruction = some (.base (.SLLI .x29 .x7 (3 : BitVec 6))) := by rw [root_getElem?_eq 563 (by unfold codeLen; omega)]; rfl
theorem dec_564 : (image.code[564]?).bind decodeInstruction = some (.base (.ADD .x29 .x5 .x29)) := by rw [root_getElem?_eq 564 (by unfold codeLen; omega)]; rfl
theorem dec_565 : (image.code[565]?).bind decodeInstruction = some (.base (.SD .x29 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 565 (by unfold codeLen; omega)]; rfl
theorem dec_566 : (image.code[566]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (1 : BitVec 12))) := by rw [root_getElem?_eq 566 (by unfold codeLen; omega)]; rfl
theorem dec_567 : (image.code[567]?).bind decodeInstruction = some (.base (.JAL .x0 (2097132 : BitVec 21))) := by rw [root_getElem?_eq 567 (by unfold codeLen; omega)]; rfl
theorem dec_568 : (image.code[568]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (42 : BitVec 12))) := by rw [root_getElem?_eq 568 (by unfold codeLen; omega)]; rfl
theorem dec_569 : (image.code[569]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 569 (by unfold codeLen; omega)]; rfl
theorem dec_570 : (image.code[570]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 570 (by unfold codeLen; omega)]; rfl
theorem dec_571 : (image.code[571]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 571 (by unfold codeLen; omega)]; rfl
theorem dec_572 : (image.code[572]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 572 (by unfold codeLen; omega)]; rfl
theorem dec_573 : (image.code[573]?).bind decodeInstruction = some (.base (.JAL .x1 (2095256 : BitVec 21))) := by rw [root_getElem?_eq 573 (by unfold codeLen; omega)]; rfl
theorem dec_574 : (image.code[574]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (248 : BitVec 12))) := by rw [root_getElem?_eq 574 (by unfold codeLen; omega)]; rfl
theorem dec_575 : (image.code[575]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 575 (by unfold codeLen; omega)]; rfl
theorem dec_576 : (image.code[576]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 576 (by unfold codeLen; omega)]; rfl
theorem dec_577 : (image.code[577]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 577 (by unfold codeLen; omega)]; rfl
theorem dec_578 : (image.code[578]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (43 : BitVec 12))) := by rw [root_getElem?_eq 578 (by unfold codeLen; omega)]; rfl
theorem dec_579 : (image.code[579]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 579 (by unfold codeLen; omega)]; rfl
theorem dec_580 : (image.code[580]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 580 (by unfold codeLen; omega)]; rfl
theorem dec_581 : (image.code[581]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (42 : BitVec 12))) := by rw [root_getElem?_eq 581 (by unfold codeLen; omega)]; rfl
theorem dec_582 : (image.code[582]?).bind decodeInstruction = some (.base (.MUL .x13 .x13 .x18)) := by rw [root_getElem?_eq 582 (by unfold codeLen; omega)]; rfl
theorem dec_583 : (image.code[583]?).bind decodeInstruction = some (.base (.ADD .x13 .x22 .x13)) := by rw [root_getElem?_eq 583 (by unfold codeLen; omega)]; rfl
theorem dec_584 : (image.code[584]?).bind decodeInstruction = some (.base (.JAL .x1 (2096528 : BitVec 21))) := by rw [root_getElem?_eq 584 (by unfold codeLen; omega)]; rfl
theorem dec_585 : (image.code[585]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 585 (by unfold codeLen; omega)]; rfl
theorem dec_586 : (image.code[586]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 586 (by unfold codeLen; omega)]; rfl
theorem dec_587 : (image.code[587]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 587 (by unfold codeLen; omega)]; rfl
theorem dec_588 : (image.code[588]?).bind decodeInstruction = some (.base (.ADDI .x11 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 588 (by unfold codeLen; omega)]; rfl
theorem dec_589 : (image.code[589]?).bind decodeInstruction = some (.base (.JAL .x1 (2095472 : BitVec 21))) := by rw [root_getElem?_eq 589 (by unfold codeLen; omega)]; rfl
theorem dec_590 : (image.code[590]?).bind decodeInstruction = some (.base (.BNE .x10 .x0 (424 : BitVec 13))) := by rw [root_getElem?_eq 590 (by unfold codeLen; omega)]; rfl
theorem dec_591 : (image.code[591]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 591 (by unfold codeLen; omega)]; rfl
theorem dec_592 : (image.code[592]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 592 (by unfold codeLen; omega)]; rfl
theorem dec_593 : (image.code[593]?).bind decodeInstruction = some (.base (.ADD .x5 .x22 .x5)) := by rw [root_getElem?_eq 593 (by unfold codeLen; omega)]; rfl
theorem dec_594 : (image.code[594]?).bind decodeInstruction = some (.base (.SLLI .x6 .x9 (3 : BitVec 6))) := by rw [root_getElem?_eq 594 (by unfold codeLen; omega)]; rfl
theorem dec_595 : (image.code[595]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 595 (by unfold codeLen; omega)]; rfl
theorem dec_596 : (image.code[596]?).bind decodeInstruction = some (.base (.LD .x5 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 596 (by unfold codeLen; omega)]; rfl
theorem dec_597 : (image.code[597]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (184 : BitVec 13))) := by rw [root_getElem?_eq 597 (by unfold codeLen; omega)]; rfl
theorem dec_598 : (image.code[598]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 598 (by unfold codeLen; omega)]; rfl
theorem dec_599 : (image.code[599]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 599 (by unfold codeLen; omega)]; rfl
theorem dec_600 : (image.code[600]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 600 (by unfold codeLen; omega)]; rfl
theorem dec_601 : (image.code[601]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 601 (by unfold codeLen; omega)]; rfl
theorem dec_602 : (image.code[602]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 602 (by unfold codeLen; omega)]; rfl
theorem dec_603 : (image.code[603]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 603 (by unfold codeLen; omega)]; rfl
theorem dec_604 : (image.code[604]?).bind decodeInstruction = some (.base (.ADDI .x12 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 604 (by unfold codeLen; omega)]; rfl
theorem dec_605 : (image.code[605]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 605 (by unfold codeLen; omega)]; rfl
theorem dec_606 : (image.code[606]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 606 (by unfold codeLen; omega)]; rfl
theorem dec_607 : (image.code[607]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 607 (by unfold codeLen; omega)]; rfl
theorem dec_608 : (image.code[608]?).bind decodeInstruction = some (.base (.BGE .x5 .x13 (48 : BitVec 13))) := by rw [root_getElem?_eq 608 (by unfold codeLen; omega)]; rfl
theorem dec_609 : (image.code[609]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 609 (by unfold codeLen; omega)]; rfl
theorem dec_610 : (image.code[610]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)) := by rw [root_getElem?_eq 610 (by unfold codeLen; omega)]; rfl
theorem dec_611 : (image.code[611]?).bind decodeInstruction = some (.base (.LD .x28 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 611 (by unfold codeLen; omega)]; rfl
theorem dec_612 : (image.code[612]?).bind decodeInstruction = some (.base (.SRLI .x30 .x28 (63 : BitVec 6))) := by rw [root_getElem?_eq 612 (by unfold codeLen; omega)]; rfl
theorem dec_613 : (image.code[613]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (1 : BitVec 6))) := by rw [root_getElem?_eq 613 (by unfold codeLen; omega)]; rfl
theorem dec_614 : (image.code[614]?).bind decodeInstruction = some (.base (.OR .x29 .x29 .x7)) := by rw [root_getElem?_eq 614 (by unfold codeLen; omega)]; rfl
theorem dec_615 : (image.code[615]?).bind decodeInstruction = some (.base (.ADDI .x7 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 615 (by unfold codeLen; omega)]; rfl
theorem dec_616 : (image.code[616]?).bind decodeInstruction = some (.base (.ADD .x28 .x10 .x6)) := by rw [root_getElem?_eq 616 (by unfold codeLen; omega)]; rfl
theorem dec_617 : (image.code[617]?).bind decodeInstruction = some (.base (.SD .x28 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 617 (by unfold codeLen; omega)]; rfl
theorem dec_618 : (image.code[618]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 618 (by unfold codeLen; omega)]; rfl
theorem dec_619 : (image.code[619]?).bind decodeInstruction = some (.base (.JAL .x0 (2097108 : BitVec 21))) := by rw [root_getElem?_eq 619 (by unfold codeLen; omega)]; rfl
theorem dec_620 : (image.code[620]?).bind decodeInstruction = some (.base (.BNE .x7 .x0 (40 : BitVec 13))) := by rw [root_getElem?_eq 620 (by unfold codeLen; omega)]; rfl
theorem dec_621 : (image.code[621]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 621 (by unfold codeLen; omega)]; rfl
theorem dec_622 : (image.code[622]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 622 (by unfold codeLen; omega)]; rfl
theorem dec_623 : (image.code[623]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 623 (by unfold codeLen; omega)]; rfl
theorem dec_624 : (image.code[624]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (42 : BitVec 12))) := by rw [root_getElem?_eq 624 (by unfold codeLen; omega)]; rfl
theorem dec_625 : (image.code[625]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 625 (by unfold codeLen; omega)]; rfl
theorem dec_626 : (image.code[626]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 626 (by unfold codeLen; omega)]; rfl
theorem dec_627 : (image.code[627]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 627 (by unfold codeLen; omega)]; rfl
theorem dec_628 : (image.code[628]?).bind decodeInstruction = some (.base (.JAL .x1 (2095468 : BitVec 21))) := by rw [root_getElem?_eq 628 (by unfold codeLen; omega)]; rfl
theorem dec_629 : (image.code[629]?).bind decodeInstruction = some (.base (.BLT .x10 .x0 (268 : BitVec 13))) := by rw [root_getElem?_eq 629 (by unfold codeLen; omega)]; rfl
theorem dec_630 : (image.code[630]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (248 : BitVec 12))) := by rw [root_getElem?_eq 630 (by unfold codeLen; omega)]; rfl
theorem dec_631 : (image.code[631]?).bind decodeInstruction = some (.base (.SLLI .x6 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 631 (by unfold codeLen; omega)]; rfl
theorem dec_632 : (image.code[632]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 632 (by unfold codeLen; omega)]; rfl
theorem dec_633 : (image.code[633]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 633 (by unfold codeLen; omega)]; rfl
theorem dec_634 : (image.code[634]?).bind decodeInstruction = some (.base (.BGE .x28 .x6 (248 : BitVec 13))) := by rw [root_getElem?_eq 634 (by unfold codeLen; omega)]; rfl
theorem dec_635 : (image.code[635]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 635 (by unfold codeLen; omega)]; rfl
theorem dec_636 : (image.code[636]?).bind decodeInstruction = some (.base (.ADD .x29 .x5 .x29)) := by rw [root_getElem?_eq 636 (by unfold codeLen; omega)]; rfl
theorem dec_637 : (image.code[637]?).bind decodeInstruction = some (.base (.LD .x30 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 637 (by unfold codeLen; omega)]; rfl
theorem dec_638 : (image.code[638]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x7)) := by rw [root_getElem?_eq 638 (by unfold codeLen; omega)]; rfl
theorem dec_639 : (image.code[639]?).bind decodeInstruction = some (.base (.SLTU .x7 .x31 .x7)) := by rw [root_getElem?_eq 639 (by unfold codeLen; omega)]; rfl
theorem dec_640 : (image.code[640]?).bind decodeInstruction = some (.base (.SD .x29 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 640 (by unfold codeLen; omega)]; rfl
theorem dec_641 : (image.code[641]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 641 (by unfold codeLen; omega)]; rfl
theorem dec_642 : (image.code[642]?).bind decodeInstruction = some (.base (.JAL .x0 (2097120 : BitVec 21))) := by rw [root_getElem?_eq 642 (by unfold codeLen; omega)]; rfl
theorem dec_643 : (image.code[643]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 643 (by unfold codeLen; omega)]; rfl
theorem dec_644 : (image.code[644]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 644 (by unfold codeLen; omega)]; rfl
theorem dec_645 : (image.code[645]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 645 (by unfold codeLen; omega)]; rfl
theorem dec_646 : (image.code[646]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 646 (by unfold codeLen; omega)]; rfl
theorem dec_647 : (image.code[647]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 647 (by unfold codeLen; omega)]; rfl
theorem dec_648 : (image.code[648]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 648 (by unfold codeLen; omega)]; rfl
theorem dec_649 : (image.code[649]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 649 (by unfold codeLen; omega)]; rfl
theorem dec_650 : (image.code[650]?).bind decodeInstruction = some (.base (.JAL .x1 (2095028 : BitVec 21))) := by rw [root_getElem?_eq 650 (by unfold codeLen; omega)]; rfl
theorem dec_651 : (image.code[651]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 651 (by unfold codeLen; omega)]; rfl
theorem dec_652 : (image.code[652]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 652 (by unfold codeLen; omega)]; rfl
theorem dec_653 : (image.code[653]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 653 (by unfold codeLen; omega)]; rfl
theorem dec_654 : (image.code[654]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 654 (by unfold codeLen; omega)]; rfl
theorem dec_655 : (image.code[655]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 655 (by unfold codeLen; omega)]; rfl
theorem dec_656 : (image.code[656]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 656 (by unfold codeLen; omega)]; rfl
theorem dec_657 : (image.code[657]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 657 (by unfold codeLen; omega)]; rfl
theorem dec_658 : (image.code[658]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 658 (by unfold codeLen; omega)]; rfl
theorem dec_659 : (image.code[659]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 659 (by unfold codeLen; omega)]; rfl
theorem dec_660 : (image.code[660]?).bind decodeInstruction = some (.base (.BGE .x5 .x13 (48 : BitVec 13))) := by rw [root_getElem?_eq 660 (by unfold codeLen; omega)]; rfl
theorem dec_661 : (image.code[661]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 661 (by unfold codeLen; omega)]; rfl
theorem dec_662 : (image.code[662]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)) := by rw [root_getElem?_eq 662 (by unfold codeLen; omega)]; rfl
theorem dec_663 : (image.code[663]?).bind decodeInstruction = some (.base (.LD .x28 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 663 (by unfold codeLen; omega)]; rfl
theorem dec_664 : (image.code[664]?).bind decodeInstruction = some (.base (.SRLI .x30 .x28 (63 : BitVec 6))) := by rw [root_getElem?_eq 664 (by unfold codeLen; omega)]; rfl
theorem dec_665 : (image.code[665]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (1 : BitVec 6))) := by rw [root_getElem?_eq 665 (by unfold codeLen; omega)]; rfl
theorem dec_666 : (image.code[666]?).bind decodeInstruction = some (.base (.OR .x29 .x29 .x7)) := by rw [root_getElem?_eq 666 (by unfold codeLen; omega)]; rfl
theorem dec_667 : (image.code[667]?).bind decodeInstruction = some (.base (.ADDI .x7 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 667 (by unfold codeLen; omega)]; rfl
theorem dec_668 : (image.code[668]?).bind decodeInstruction = some (.base (.ADD .x28 .x10 .x6)) := by rw [root_getElem?_eq 668 (by unfold codeLen; omega)]; rfl
theorem dec_669 : (image.code[669]?).bind decodeInstruction = some (.base (.SD .x28 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 669 (by unfold codeLen; omega)]; rfl
theorem dec_670 : (image.code[670]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 670 (by unfold codeLen; omega)]; rfl
theorem dec_671 : (image.code[671]?).bind decodeInstruction = some (.base (.JAL .x0 (2097108 : BitVec 21))) := by rw [root_getElem?_eq 671 (by unfold codeLen; omega)]; rfl
theorem dec_672 : (image.code[672]?).bind decodeInstruction = some (.base (.BNE .x7 .x0 (40 : BitVec 13))) := by rw [root_getElem?_eq 672 (by unfold codeLen; omega)]; rfl
theorem dec_673 : (image.code[673]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 673 (by unfold codeLen; omega)]; rfl
theorem dec_674 : (image.code[674]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 674 (by unfold codeLen; omega)]; rfl
theorem dec_675 : (image.code[675]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 675 (by unfold codeLen; omega)]; rfl
theorem dec_676 : (image.code[676]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (42 : BitVec 12))) := by rw [root_getElem?_eq 676 (by unfold codeLen; omega)]; rfl
theorem dec_677 : (image.code[677]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 677 (by unfold codeLen; omega)]; rfl
theorem dec_678 : (image.code[678]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 678 (by unfold codeLen; omega)]; rfl
theorem dec_679 : (image.code[679]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 679 (by unfold codeLen; omega)]; rfl
theorem dec_680 : (image.code[680]?).bind decodeInstruction = some (.base (.JAL .x1 (2095260 : BitVec 21))) := by rw [root_getElem?_eq 680 (by unfold codeLen; omega)]; rfl
theorem dec_681 : (image.code[681]?).bind decodeInstruction = some (.base (.BGE .x0 .x10 (60 : BitVec 13))) := by rw [root_getElem?_eq 681 (by unfold codeLen; omega)]; rfl
theorem dec_682 : (image.code[682]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (248 : BitVec 12))) := by rw [root_getElem?_eq 682 (by unfold codeLen; omega)]; rfl
theorem dec_683 : (image.code[683]?).bind decodeInstruction = some (.base (.SLLI .x6 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 683 (by unfold codeLen; omega)]; rfl
theorem dec_684 : (image.code[684]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 684 (by unfold codeLen; omega)]; rfl
theorem dec_685 : (image.code[685]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 685 (by unfold codeLen; omega)]; rfl
theorem dec_686 : (image.code[686]?).bind decodeInstruction = some (.base (.BGE .x28 .x6 (40 : BitVec 13))) := by rw [root_getElem?_eq 686 (by unfold codeLen; omega)]; rfl
theorem dec_687 : (image.code[687]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 687 (by unfold codeLen; omega)]; rfl
theorem dec_688 : (image.code[688]?).bind decodeInstruction = some (.base (.ADD .x29 .x5 .x29)) := by rw [root_getElem?_eq 688 (by unfold codeLen; omega)]; rfl
theorem dec_689 : (image.code[689]?).bind decodeInstruction = some (.base (.LD .x30 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 689 (by unfold codeLen; omega)]; rfl
theorem dec_690 : (image.code[690]?).bind decodeInstruction = some (.base (.SLTU .x31 .x30 .x7)) := by rw [root_getElem?_eq 690 (by unfold codeLen; omega)]; rfl
theorem dec_691 : (image.code[691]?).bind decodeInstruction = some (.base (.SUB .x30 .x30 .x7)) := by rw [root_getElem?_eq 691 (by unfold codeLen; omega)]; rfl
theorem dec_692 : (image.code[692]?).bind decodeInstruction = some (.base (.ADDI .x7 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 692 (by unfold codeLen; omega)]; rfl
theorem dec_693 : (image.code[693]?).bind decodeInstruction = some (.base (.SD .x29 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 693 (by unfold codeLen; omega)]; rfl
theorem dec_694 : (image.code[694]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 694 (by unfold codeLen; omega)]; rfl
theorem dec_695 : (image.code[695]?).bind decodeInstruction = some (.base (.JAL .x0 (2097116 : BitVec 21))) := by rw [root_getElem?_eq 695 (by unfold codeLen; omega)]; rfl
theorem dec_696 : (image.code[696]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (56 : BitVec 12))) := by rw [root_getElem?_eq 696 (by unfold codeLen; omega)]; rfl
theorem dec_697 : (image.code[697]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 697 (by unfold codeLen; omega)]; rfl
theorem dec_698 : (image.code[698]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (48 : BitVec 12))) := by rw [root_getElem?_eq 698 (by unfold codeLen; omega)]; rfl
theorem dec_699 : (image.code[699]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (224 : BitVec 12))) := by rw [root_getElem?_eq 699 (by unfold codeLen; omega)]; rfl
theorem dec_700 : (image.code[700]?).bind decodeInstruction = some (.base (.SD .x21 .x11 (216 : BitVec 12))) := by rw [root_getElem?_eq 700 (by unfold codeLen; omega)]; rfl
theorem dec_701 : (image.code[701]?).bind decodeInstruction = some (.base (.ADDI .x11 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 701 (by unfold codeLen; omega)]; rfl
theorem dec_702 : (image.code[702]?).bind decodeInstruction = some (.base (.JAL .x1 (2094708 : BitVec 21))) := by rw [root_getElem?_eq 702 (by unfold codeLen; omega)]; rfl
theorem dec_703 : (image.code[703]?).bind decodeInstruction = some (.base (.SLLI .x5 .x9 (6 : BitVec 6))) := by rw [root_getElem?_eq 703 (by unfold codeLen; omega)]; rfl
theorem dec_704 : (image.code[704]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 704 (by unfold codeLen; omega)]; rfl
theorem dec_705 : (image.code[705]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 705 (by unfold codeLen; omega)]; rfl
theorem dec_706 : (image.code[706]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 706 (by unfold codeLen; omega)]; rfl
theorem dec_707 : (image.code[707]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (192 : BitVec 13))) := by rw [root_getElem?_eq 707 (by unfold codeLen; omega)]; rfl
theorem dec_708 : (image.code[708]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (25 : BitVec 12))) := by rw [root_getElem?_eq 708 (by unfold codeLen; omega)]; rfl
theorem dec_709 : (image.code[709]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 709 (by unfold codeLen; omega)]; rfl
theorem dec_710 : (image.code[710]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 710 (by unfold codeLen; omega)]; rfl
theorem dec_711 : (image.code[711]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (224 : BitVec 12))) := by rw [root_getElem?_eq 711 (by unfold codeLen; omega)]; rfl
theorem dec_712 : (image.code[712]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 712 (by unfold codeLen; omega)]; rfl
theorem dec_713 : (image.code[713]?).bind decodeInstruction = some (.base (.JAL .x1 (2094696 : BitVec 21))) := by rw [root_getElem?_eq 713 (by unfold codeLen; omega)]; rfl
theorem dec_714 : (image.code[714]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 714 (by unfold codeLen; omega)]; rfl
theorem dec_715 : (image.code[715]?).bind decodeInstruction = some (.base (.SRLI .x6 .x5 (6 : BitVec 6))) := by rw [root_getElem?_eq 715 (by unfold codeLen; omega)]; rfl
theorem dec_716 : (image.code[716]?).bind decodeInstruction = some (.base (.SLLI .x6 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 716 (by unfold codeLen; omega)]; rfl
theorem dec_717 : (image.code[717]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (25 : BitVec 12))) := by rw [root_getElem?_eq 717 (by unfold codeLen; omega)]; rfl
theorem dec_718 : (image.code[718]?).bind decodeInstruction = some (.base (.MUL .x7 .x7 .x18)) := by rw [root_getElem?_eq 718 (by unfold codeLen; omega)]; rfl
theorem dec_719 : (image.code[719]?).bind decodeInstruction = some (.base (.ADD .x7 .x22 .x7)) := by rw [root_getElem?_eq 719 (by unfold codeLen; omega)]; rfl
theorem dec_720 : (image.code[720]?).bind decodeInstruction = some (.base (.ADD .x6 .x7 .x6)) := by rw [root_getElem?_eq 720 (by unfold codeLen; omega)]; rfl
theorem dec_721 : (image.code[721]?).bind decodeInstruction = some (.base (.LD .x28 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 721 (by unfold codeLen; omega)]; rfl
theorem dec_722 : (image.code[722]?).bind decodeInstruction = some (.base (.ANDI .x29 .x5 (63 : BitVec 12))) := by rw [root_getElem?_eq 722 (by unfold codeLen; omega)]; rfl
theorem dec_723 : (image.code[723]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 723 (by unfold codeLen; omega)]; rfl
theorem dec_724 : (image.code[724]?).bind decodeInstruction = some (.base (.SLL .x30 .x30 .x29)) := by rw [root_getElem?_eq 724 (by unfold codeLen; omega)]; rfl
theorem dec_725 : (image.code[725]?).bind decodeInstruction = some (.base (.OR .x28 .x28 .x30)) := by rw [root_getElem?_eq 725 (by unfold codeLen; omega)]; rfl
theorem dec_726 : (image.code[726]?).bind decodeInstruction = some (.base (.SD .x6 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 726 (by unfold codeLen; omega)]; rfl
theorem dec_727 : (image.code[727]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (26 : BitVec 12))) := by rw [root_getElem?_eq 727 (by unfold codeLen; omega)]; rfl
theorem dec_728 : (image.code[728]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 728 (by unfold codeLen; omega)]; rfl
theorem dec_729 : (image.code[729]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 729 (by unfold codeLen; omega)]; rfl
theorem dec_730 : (image.code[730]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (25 : BitVec 12))) := by rw [root_getElem?_eq 730 (by unfold codeLen; omega)]; rfl
theorem dec_731 : (image.code[731]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 731 (by unfold codeLen; omega)]; rfl
theorem dec_732 : (image.code[732]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 732 (by unfold codeLen; omega)]; rfl
theorem dec_733 : (image.code[733]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (25 : BitVec 12))) := by rw [root_getElem?_eq 733 (by unfold codeLen; omega)]; rfl
theorem dec_734 : (image.code[734]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 734 (by unfold codeLen; omega)]; rfl
theorem dec_735 : (image.code[735]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 735 (by unfold codeLen; omega)]; rfl
theorem dec_736 : (image.code[736]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 736 (by unfold codeLen; omega)]; rfl
theorem dec_737 : (image.code[737]?).bind decodeInstruction = some (.base (.JAL .x1 (2095100 : BitVec 21))) := by rw [root_getElem?_eq 737 (by unfold codeLen; omega)]; rfl
theorem dec_738 : (image.code[738]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (26 : BitVec 12))) := by rw [root_getElem?_eq 738 (by unfold codeLen; omega)]; rfl
theorem dec_739 : (image.code[739]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 739 (by unfold codeLen; omega)]; rfl
theorem dec_740 : (image.code[740]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 740 (by unfold codeLen; omega)]; rfl
theorem dec_741 : (image.code[741]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (216 : BitVec 12))) := by rw [root_getElem?_eq 741 (by unfold codeLen; omega)]; rfl
theorem dec_742 : (image.code[742]?).bind decodeInstruction = some (.base (.SLLI .x12 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 742 (by unfold codeLen; omega)]; rfl
theorem dec_743 : (image.code[743]?).bind decodeInstruction = some (.base (.JAL .x1 (2095008 : BitVec 21))) := by rw [root_getElem?_eq 743 (by unfold codeLen; omega)]; rfl
theorem dec_744 : (image.code[744]?).bind decodeInstruction = some (.base (.BLT .x0 .x10 (28 : BitVec 13))) := by rw [root_getElem?_eq 744 (by unfold codeLen; omega)]; rfl
theorem dec_745 : (image.code[745]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (224 : BitVec 12))) := by rw [root_getElem?_eq 745 (by unfold codeLen; omega)]; rfl
theorem dec_746 : (image.code[746]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (25 : BitVec 12))) := by rw [root_getElem?_eq 746 (by unfold codeLen; omega)]; rfl
theorem dec_747 : (image.code[747]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 747 (by unfold codeLen; omega)]; rfl
theorem dec_748 : (image.code[748]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 748 (by unfold codeLen; omega)]; rfl
theorem dec_749 : (image.code[749]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 749 (by unfold codeLen; omega)]; rfl
theorem dec_750 : (image.code[750]?).bind decodeInstruction = some (.base (.JAL .x1 (2094548 : BitVec 21))) := by rw [root_getElem?_eq 750 (by unfold codeLen; omega)]; rfl
theorem dec_751 : (image.code[751]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 751 (by unfold codeLen; omega)]; rfl
theorem dec_752 : (image.code[752]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 752 (by unfold codeLen; omega)]; rfl
theorem dec_753 : (image.code[753]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 753 (by unfold codeLen; omega)]; rfl
theorem dec_754 : (image.code[754]?).bind decodeInstruction = some (.base (.JAL .x0 (2096960 : BitVec 21))) := by rw [root_getElem?_eq 754 (by unfold codeLen; omega)]; rfl
theorem dec_755 : (image.code[755]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (48 : BitVec 12))) := by rw [root_getElem?_eq 755 (by unfold codeLen; omega)]; rfl
theorem dec_756 : (image.code[756]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 756 (by unfold codeLen; omega)]; rfl
theorem dec_757 : (image.code[757]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 757 (by unfold codeLen; omega)]; rfl
theorem dec_758 : (image.code[758]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 758 (by unfold codeLen; omega)]; rfl
theorem dec_759 : (image.code[759]?).bind decodeInstruction = some (.base (.BGE .x5 .x13 (52 : BitVec 13))) := by rw [root_getElem?_eq 759 (by unfold codeLen; omega)]; rfl
theorem dec_760 : (image.code[760]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 760 (by unfold codeLen; omega)]; rfl
theorem dec_761 : (image.code[761]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)) := by rw [root_getElem?_eq 761 (by unfold codeLen; omega)]; rfl
theorem dec_762 : (image.code[762]?).bind decodeInstruction = some (.base (.LD .x28 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 762 (by unfold codeLen; omega)]; rfl
theorem dec_763 : (image.code[763]?).bind decodeInstruction = some (.base (.MUL .x29 .x28 .x12)) := by rw [root_getElem?_eq 763 (by unfold codeLen; omega)]; rfl
theorem dec_764 : (image.code[764]?).bind decodeInstruction = some (.base (.MULHU .x30 .x28 .x12)) := by rw [root_getElem?_eq 764 (by unfold codeLen; omega)]; rfl
theorem dec_765 : (image.code[765]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x7)) := by rw [root_getElem?_eq 765 (by unfold codeLen; omega)]; rfl
theorem dec_766 : (image.code[766]?).bind decodeInstruction = some (.base (.SLTU .x29 .x31 .x29)) := by rw [root_getElem?_eq 766 (by unfold codeLen; omega)]; rfl
theorem dec_767 : (image.code[767]?).bind decodeInstruction = some (.base (.ADD .x7 .x30 .x29)) := by rw [root_getElem?_eq 767 (by unfold codeLen; omega)]; rfl
theorem dec_768 : (image.code[768]?).bind decodeInstruction = some (.base (.ADD .x28 .x10 .x6)) := by rw [root_getElem?_eq 768 (by unfold codeLen; omega)]; rfl
theorem dec_769 : (image.code[769]?).bind decodeInstruction = some (.base (.SD .x28 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 769 (by unfold codeLen; omega)]; rfl
theorem dec_770 : (image.code[770]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 770 (by unfold codeLen; omega)]; rfl
theorem dec_771 : (image.code[771]?).bind decodeInstruction = some (.base (.JAL .x0 (2097104 : BitVec 21))) := by rw [root_getElem?_eq 771 (by unfold codeLen; omega)]; rfl
theorem dec_772 : (image.code[772]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 772 (by unfold codeLen; omega)]; rfl
theorem dec_773 : (image.code[773]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 773 (by unfold codeLen; omega)]; rfl
theorem dec_774 : (image.code[774]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 774 (by unfold codeLen; omega)]; rfl
theorem dec_775 : (image.code[775]?).bind decodeInstruction = some (.base (.BGE .x5 .x12 (36 : BitVec 13))) := by rw [root_getElem?_eq 775 (by unfold codeLen; omega)]; rfl
theorem dec_776 : (image.code[776]?).bind decodeInstruction = some (.base (.BGE .x5 .x13 (60 : BitVec 13))) := by rw [root_getElem?_eq 776 (by unfold codeLen; omega)]; rfl
theorem dec_777 : (image.code[777]?).bind decodeInstruction = some (.base (.SLLI .x7 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 777 (by unfold codeLen; omega)]; rfl
theorem dec_778 : (image.code[778]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x7)) := by rw [root_getElem?_eq 778 (by unfold codeLen; omega)]; rfl
theorem dec_779 : (image.code[779]?).bind decodeInstruction = some (.base (.LD .x6 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 779 (by unfold codeLen; omega)]; rfl
theorem dec_780 : (image.code[780]?).bind decodeInstruction = some (.base (.ADD .x28 .x10 .x7)) := by rw [root_getElem?_eq 780 (by unfold codeLen; omega)]; rfl
theorem dec_781 : (image.code[781]?).bind decodeInstruction = some (.base (.SD .x28 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 781 (by unfold codeLen; omega)]; rfl
theorem dec_782 : (image.code[782]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 782 (by unfold codeLen; omega)]; rfl
theorem dec_783 : (image.code[783]?).bind decodeInstruction = some (.base (.JAL .x0 (2097120 : BitVec 21))) := by rw [root_getElem?_eq 783 (by unfold codeLen; omega)]; rfl
theorem dec_784 : (image.code[784]?).bind decodeInstruction = some (.base (.SRAI .x6 .x6 (63 : BitVec 6))) := by rw [root_getElem?_eq 784 (by unfold codeLen; omega)]; rfl
theorem dec_785 : (image.code[785]?).bind decodeInstruction = some (.base (.BGE .x5 .x13 (24 : BitVec 13))) := by rw [root_getElem?_eq 785 (by unfold codeLen; omega)]; rfl
theorem dec_786 : (image.code[786]?).bind decodeInstruction = some (.base (.SLLI .x7 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 786 (by unfold codeLen; omega)]; rfl
theorem dec_787 : (image.code[787]?).bind decodeInstruction = some (.base (.ADD .x28 .x10 .x7)) := by rw [root_getElem?_eq 787 (by unfold codeLen; omega)]; rfl
theorem dec_788 : (image.code[788]?).bind decodeInstruction = some (.base (.SD .x28 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 788 (by unfold codeLen; omega)]; rfl
theorem dec_789 : (image.code[789]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 789 (by unfold codeLen; omega)]; rfl
theorem dec_790 : (image.code[790]?).bind decodeInstruction = some (.base (.JAL .x0 (2097132 : BitVec 21))) := by rw [root_getElem?_eq 790 (by unfold codeLen; omega)]; rfl
theorem dec_791 : (image.code[791]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 791 (by unfold codeLen; omega)]; rfl
theorem dec_792 : (image.code[792]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (16 : BitVec 12))) := by rw [root_getElem?_eq 792 (by unfold codeLen; omega)]; rfl
theorem dec_793 : (image.code[793]?).bind decodeInstruction = some (.base (.MUL .x5 .x10 .x27)) := by rw [root_getElem?_eq 793 (by unfold codeLen; omega)]; rfl
theorem dec_794 : (image.code[794]?).bind decodeInstruction = some (.base (.ADD .x5 .x19 .x5)) := by rw [root_getElem?_eq 794 (by unfold codeLen; omega)]; rfl
theorem dec_795 : (image.code[795]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (216 : BitVec 12))) := by rw [root_getElem?_eq 795 (by unfold codeLen; omega)]; rfl
theorem dec_796 : (image.code[796]?).bind decodeInstruction = some (.base (.MUL .x5 .x11 .x27)) := by rw [root_getElem?_eq 796 (by unfold codeLen; omega)]; rfl
theorem dec_797 : (image.code[797]?).bind decodeInstruction = some (.base (.ADD .x5 .x19 .x5)) := by rw [root_getElem?_eq 797 (by unfold codeLen; omega)]; rfl
theorem dec_798 : (image.code[798]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (224 : BitVec 12))) := by rw [root_getElem?_eq 798 (by unfold codeLen; omega)]; rfl
theorem dec_799 : (image.code[799]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 799 (by unfold codeLen; omega)]; rfl
theorem dec_800 : (image.code[800]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 800 (by unfold codeLen; omega)]; rfl
theorem dec_801 : (image.code[801]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 801 (by unfold codeLen; omega)]; rfl
theorem dec_802 : (image.code[802]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (5 : BitVec 12))) := by rw [root_getElem?_eq 802 (by unfold codeLen; omega)]; rfl
theorem dec_803 : (image.code[803]?).bind decodeInstruction = some (.base (.JAL .x1 (2094304 : BitVec 21))) := by rw [root_getElem?_eq 803 (by unfold codeLen; omega)]; rfl
theorem dec_804 : (image.code[804]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 804 (by unfold codeLen; omega)]; rfl
theorem dec_805 : (image.code[805]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 805 (by unfold codeLen; omega)]; rfl
theorem dec_806 : (image.code[806]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 806 (by unfold codeLen; omega)]; rfl
theorem dec_807 : (image.code[807]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (136 : BitVec 13))) := by rw [root_getElem?_eq 807 (by unfold codeLen; omega)]; rfl
theorem dec_808 : (image.code[808]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 808 (by unfold codeLen; omega)]; rfl
theorem dec_809 : (image.code[809]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x6)) := by rw [root_getElem?_eq 809 (by unfold codeLen; omega)]; rfl
theorem dec_810 : (image.code[810]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (216 : BitVec 12))) := by rw [root_getElem?_eq 810 (by unfold codeLen; omega)]; rfl
theorem dec_811 : (image.code[811]?).bind decodeInstruction = some (.base (.ADD .x11 .x7 .x6)) := by rw [root_getElem?_eq 811 (by unfold codeLen; omega)]; rfl
theorem dec_812 : (image.code[812]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (224 : BitVec 12))) := by rw [root_getElem?_eq 812 (by unfold codeLen; omega)]; rfl
theorem dec_813 : (image.code[813]?).bind decodeInstruction = some (.base (.ADD .x12 .x7 .x6)) := by rw [root_getElem?_eq 813 (by unfold codeLen; omega)]; rfl
theorem dec_814 : (image.code[814]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 814 (by unfold codeLen; omega)]; rfl
theorem dec_815 : (image.code[815]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 815 (by unfold codeLen; omega)]; rfl
theorem dec_816 : (image.code[816]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 816 (by unfold codeLen; omega)]; rfl
theorem dec_817 : (image.code[817]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 817 (by unfold codeLen; omega)]; rfl
theorem dec_818 : (image.code[818]?).bind decodeInstruction = some (.base (.ADDI .x18 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 818 (by unfold codeLen; omega)]; rfl
theorem dec_819 : (image.code[819]?).bind decodeInstruction = some (.base (.JAL .x1 (2094952 : BitVec 21))) := by rw [root_getElem?_eq 819 (by unfold codeLen; omega)]; rfl
theorem dec_820 : (image.code[820]?).bind decodeInstruction = some (.base (.SLLI .x18 .x9 (3 : BitVec 6))) := by rw [root_getElem?_eq 820 (by unfold codeLen; omega)]; rfl
theorem dec_821 : (image.code[821]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 821 (by unfold codeLen; omega)]; rfl
theorem dec_822 : (image.code[822]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 822 (by unfold codeLen; omega)]; rfl
theorem dec_823 : (image.code[823]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 823 (by unfold codeLen; omega)]; rfl
theorem dec_824 : (image.code[824]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 824 (by unfold codeLen; omega)]; rfl
theorem dec_825 : (image.code[825]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 825 (by unfold codeLen; omega)]; rfl
theorem dec_826 : (image.code[826]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (5 : BitVec 12))) := by rw [root_getElem?_eq 826 (by unfold codeLen; omega)]; rfl
theorem dec_827 : (image.code[827]?).bind decodeInstruction = some (.base (.JAL .x1 (2096936 : BitVec 21))) := by rw [root_getElem?_eq 827 (by unfold codeLen; omega)]; rfl
theorem dec_828 : (image.code[828]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 828 (by unfold codeLen; omega)]; rfl
theorem dec_829 : (image.code[829]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 829 (by unfold codeLen; omega)]; rfl
theorem dec_830 : (image.code[830]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 830 (by unfold codeLen; omega)]; rfl
theorem dec_831 : (image.code[831]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 831 (by unfold codeLen; omega)]; rfl
theorem dec_832 : (image.code[832]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 832 (by unfold codeLen; omega)]; rfl
theorem dec_833 : (image.code[833]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 833 (by unfold codeLen; omega)]; rfl
theorem dec_834 : (image.code[834]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 834 (by unfold codeLen; omega)]; rfl
theorem dec_835 : (image.code[835]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (5 : BitVec 12))) := by rw [root_getElem?_eq 835 (by unfold codeLen; omega)]; rfl
theorem dec_836 : (image.code[836]?).bind decodeInstruction = some (.base (.JAL .x1 (2094340 : BitVec 21))) := by rw [root_getElem?_eq 836 (by unfold codeLen; omega)]; rfl
theorem dec_837 : (image.code[837]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 837 (by unfold codeLen; omega)]; rfl
theorem dec_838 : (image.code[838]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 838 (by unfold codeLen; omega)]; rfl
theorem dec_839 : (image.code[839]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 839 (by unfold codeLen; omega)]; rfl
theorem dec_840 : (image.code[840]?).bind decodeInstruction = some (.base (.JAL .x0 (2097016 : BitVec 21))) := by rw [root_getElem?_eq 840 (by unfold codeLen; omega)]; rfl
theorem dec_841 : (image.code[841]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 841 (by unfold codeLen; omega)]; rfl
theorem dec_842 : (image.code[842]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 842 (by unfold codeLen; omega)]; rfl
theorem dec_843 : (image.code[843]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 843 (by unfold codeLen; omega)]; rfl
theorem dec_844 : (image.code[844]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 844 (by unfold codeLen; omega)]; rfl
theorem dec_845 : (image.code[845]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (5 : BitVec 12))) := by rw [root_getElem?_eq 845 (by unfold codeLen; omega)]; rfl
theorem dec_846 : (image.code[846]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 846 (by unfold codeLen; omega)]; rfl
theorem dec_847 : (image.code[847]?).bind decodeInstruction = some (.base (.JAL .x1 (2096856 : BitVec 21))) := by rw [root_getElem?_eq 847 (by unfold codeLen; omega)]; rfl
theorem dec_848 : (image.code[848]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (16 : BitVec 12))) := by rw [root_getElem?_eq 848 (by unfold codeLen; omega)]; rfl
theorem dec_849 : (image.code[849]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 849 (by unfold codeLen; omega)]; rfl
theorem dec_850 : (image.code[850]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (8 : BitVec 12))) := by rw [root_getElem?_eq 850 (by unfold codeLen; omega)]; rfl
theorem dec_851 : (image.code[851]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 851 (by unfold codeLen; omega)]; rfl
theorem dec_852 : (image.code[852]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (72 : BitVec 12))) := by rw [root_getElem?_eq 852 (by unfold codeLen; omega)]; rfl
theorem dec_853 : (image.code[853]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 853 (by unfold codeLen; omega)]; rfl
theorem dec_854 : (image.code[854]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 854 (by unfold codeLen; omega)]; rfl
theorem dec_855 : (image.code[855]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (88 : BitVec 12))) := by rw [root_getElem?_eq 855 (by unfold codeLen; omega)]; rfl
theorem dec_856 : (image.code[856]?).bind decodeInstruction = some (.base (.ADD .x6 .x6 .x7)) := by rw [root_getElem?_eq 856 (by unfold codeLen; omega)]; rfl
theorem dec_857 : (image.code[857]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (432 : BitVec 13))) := by rw [root_getElem?_eq 857 (by unfold codeLen; omega)]; rfl
theorem dec_858 : (image.code[858]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 858 (by unfold codeLen; omega)]; rfl
theorem dec_859 : (image.code[859]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 859 (by unfold codeLen; omega)]; rfl
theorem dec_860 : (image.code[860]?).bind decodeInstruction = some (.base (.JAL .x1 (2096880 : BitVec 21))) := by rw [root_getElem?_eq 860 (by unfold codeLen; omega)]; rfl
theorem dec_861 : (image.code[861]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 861 (by unfold codeLen; omega)]; rfl
theorem dec_862 : (image.code[862]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 862 (by unfold codeLen; omega)]; rfl
theorem dec_863 : (image.code[863]?).bind decodeInstruction = some (.base (.ADD .x10 .x24 .x5)) := by rw [root_getElem?_eq 863 (by unfold codeLen; omega)]; rfl
theorem dec_864 : (image.code[864]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 864 (by unfold codeLen; omega)]; rfl
theorem dec_865 : (image.code[865]?).bind decodeInstruction = some (.base (.JAL .x1 (2094056 : BitVec 21))) := by rw [root_getElem?_eq 865 (by unfold codeLen; omega)]; rfl
theorem dec_866 : (image.code[866]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 866 (by unfold codeLen; omega)]; rfl
theorem dec_867 : (image.code[867]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 867 (by unfold codeLen; omega)]; rfl
theorem dec_868 : (image.code[868]?).bind decodeInstruction = some (.base (.ADD .x5 .x24 .x5)) := by rw [root_getElem?_eq 868 (by unfold codeLen; omega)]; rfl
theorem dec_869 : (image.code[869]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (72 : BitVec 12))) := by rw [root_getElem?_eq 869 (by unfold codeLen; omega)]; rfl
theorem dec_870 : (image.code[870]?).bind decodeInstruction = some (.base (.ADD .x10 .x5 .x6)) := by rw [root_getElem?_eq 870 (by unfold codeLen; omega)]; rfl
theorem dec_871 : (image.code[871]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 871 (by unfold codeLen; omega)]; rfl
theorem dec_872 : (image.code[872]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 872 (by unfold codeLen; omega)]; rfl
theorem dec_873 : (image.code[873]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 873 (by unfold codeLen; omega)]; rfl
theorem dec_874 : (image.code[874]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (5 : BitVec 12))) := by rw [root_getElem?_eq 874 (by unfold codeLen; omega)]; rfl
theorem dec_875 : (image.code[875]?).bind decodeInstruction = some (.base (.JAL .x1 (2094048 : BitVec 21))) := by rw [root_getElem?_eq 875 (by unfold codeLen; omega)]; rfl
theorem dec_876 : (image.code[876]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 876 (by unfold codeLen; omega)]; rfl
theorem dec_877 : (image.code[877]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 877 (by unfold codeLen; omega)]; rfl
theorem dec_878 : (image.code[878]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 878 (by unfold codeLen; omega)]; rfl
theorem dec_879 : (image.code[879]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 879 (by unfold codeLen; omega)]; rfl
theorem dec_880 : (image.code[880]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (200 : BitVec 13))) := by rw [root_getElem?_eq 880 (by unfold codeLen; omega)]; rfl
theorem dec_881 : (image.code[881]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 881 (by unfold codeLen; omega)]; rfl
theorem dec_882 : (image.code[882]?).bind decodeInstruction = some (.base (.BEQ .x6 .x7 (60 : BitVec 13))) := by rw [root_getElem?_eq 882 (by unfold codeLen; omega)]; rfl
theorem dec_883 : (image.code[883]?).bind decodeInstruction = some (.base (.ADDI .x28 .x6 (4095 : BitVec 12))) := by rw [root_getElem?_eq 883 (by unfold codeLen; omega)]; rfl
theorem dec_884 : (image.code[884]?).bind decodeInstruction = some (.base (.MUL .x28 .x6 .x28)) := by rw [root_getElem?_eq 884 (by unfold codeLen; omega)]; rfl
theorem dec_885 : (image.code[885]?).bind decodeInstruction = some (.base (.SRLI .x28 .x28 (1 : BitVec 6))) := by rw [root_getElem?_eq 885 (by unfold codeLen; omega)]; rfl
theorem dec_886 : (image.code[886]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x5)) := by rw [root_getElem?_eq 886 (by unfold codeLen; omega)]; rfl
theorem dec_887 : (image.code[887]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (80 : BitVec 12))) := by rw [root_getElem?_eq 887 (by unfold codeLen; omega)]; rfl
theorem dec_888 : (image.code[888]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x11)) := by rw [root_getElem?_eq 888 (by unfold codeLen; omega)]; rfl
theorem dec_889 : (image.code[889]?).bind decodeInstruction = some (.base (.ADD .x11 .x26 .x28)) := by rw [root_getElem?_eq 889 (by unfold codeLen; omega)]; rfl
theorem dec_890 : (image.code[890]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 890 (by unfold codeLen; omega)]; rfl
theorem dec_891 : (image.code[891]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 891 (by unfold codeLen; omega)]; rfl
theorem dec_892 : (image.code[892]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 892 (by unfold codeLen; omega)]; rfl
theorem dec_893 : (image.code[893]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (10 : BitVec 12))) := by rw [root_getElem?_eq 893 (by unfold codeLen; omega)]; rfl
theorem dec_894 : (image.code[894]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (12 : BitVec 12))) := by rw [root_getElem?_eq 894 (by unfold codeLen; omega)]; rfl
theorem dec_895 : (image.code[895]?).bind decodeInstruction = some (.base (.JAL .x1 (2096664 : BitVec 21))) := by rw [root_getElem?_eq 895 (by unfold codeLen; omega)]; rfl
theorem dec_896 : (image.code[896]?).bind decodeInstruction = some (.base (.JAL .x0 (32 : BitVec 21))) := by rw [root_getElem?_eq 896 (by unfold codeLen; omega)]; rfl
theorem dec_897 : (image.code[897]?).bind decodeInstruction = some (.base (.MUL .x28 .x5 .x18)) := by rw [root_getElem?_eq 897 (by unfold codeLen; omega)]; rfl
theorem dec_898 : (image.code[898]?).bind decodeInstruction = some (.base (.ADD .x11 .x25 .x28)) := by rw [root_getElem?_eq 898 (by unfold codeLen; omega)]; rfl
theorem dec_899 : (image.code[899]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 899 (by unfold codeLen; omega)]; rfl
theorem dec_900 : (image.code[900]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 900 (by unfold codeLen; omega)]; rfl
theorem dec_901 : (image.code[901]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 901 (by unfold codeLen; omega)]; rfl
theorem dec_902 : (image.code[902]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (12 : BitVec 12))) := by rw [root_getElem?_eq 902 (by unfold codeLen; omega)]; rfl
theorem dec_903 : (image.code[903]?).bind decodeInstruction = some (.base (.JAL .x1 (2093936 : BitVec 21))) := by rw [root_getElem?_eq 903 (by unfold codeLen; omega)]; rfl
theorem dec_904 : (image.code[904]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (1792 : BitVec 12))) := by rw [root_getElem?_eq 904 (by unfold codeLen; omega)]; rfl
theorem dec_905 : (image.code[905]?).bind decodeInstruction = some (.base (.ADDI .x11 .x22 (1568 : BitVec 12))) := by rw [root_getElem?_eq 905 (by unfold codeLen; omega)]; rfl
theorem dec_906 : (image.code[906]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (12 : BitVec 12))) := by rw [root_getElem?_eq 906 (by unfold codeLen; omega)]; rfl
theorem dec_907 : (image.code[907]?).bind decodeInstruction = some (.base (.ADDI .x13 .x13 (0 : BitVec 12))) := by rw [root_getElem?_eq 907 (by unfold codeLen; omega)]; rfl
theorem dec_908 : (image.code[908]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 908 (by unfold codeLen; omega)]; rfl
theorem dec_909 : (image.code[909]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 909 (by unfold codeLen; omega)]; rfl
theorem dec_910 : (image.code[910]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 910 (by unfold codeLen; omega)]; rfl
theorem dec_911 : (image.code[911]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 911 (by unfold codeLen; omega)]; rfl
theorem dec_912 : (image.code[912]?).bind decodeInstruction = some (.base (.ADD .x12 .x24 .x5)) := by rw [root_getElem?_eq 912 (by unfold codeLen; omega)]; rfl
theorem dec_913 : (image.code[913]?).bind decodeInstruction = some (.base (.ADDI .x18 .x0 (96 : BitVec 12))) := by rw [root_getElem?_eq 913 (by unfold codeLen; omega)]; rfl
theorem dec_914 : (image.code[914]?).bind decodeInstruction = some (.base (.JAL .x1 (2094572 : BitVec 21))) := by rw [root_getElem?_eq 914 (by unfold codeLen; omega)]; rfl
theorem dec_915 : (image.code[915]?).bind decodeInstruction = some (.base (.ADDI .x18 .x0 (112 : BitVec 12))) := by rw [root_getElem?_eq 915 (by unfold codeLen; omega)]; rfl
theorem dec_916 : (image.code[916]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 916 (by unfold codeLen; omega)]; rfl
theorem dec_917 : (image.code[917]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 917 (by unfold codeLen; omega)]; rfl
theorem dec_918 : (image.code[918]?).bind decodeInstruction = some (.base (.ADD .x10 .x24 .x5)) := by rw [root_getElem?_eq 918 (by unfold codeLen; omega)]; rfl
theorem dec_919 : (image.code[919]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 919 (by unfold codeLen; omega)]; rfl
theorem dec_920 : (image.code[920]?).bind decodeInstruction = some (.base (.ADDI .x6 .x22 (1792 : BitVec 12))) := by rw [root_getElem?_eq 920 (by unfold codeLen; omega)]; rfl
theorem dec_921 : (image.code[921]?).bind decodeInstruction = some (.base (.ADDI .x12 .x6 (72 : BitVec 12))) := by rw [root_getElem?_eq 921 (by unfold codeLen; omega)]; rfl
theorem dec_922 : (image.code[922]?).bind decodeInstruction = some (.base (.ADDI .x18 .x18 (0 : BitVec 12))) := by rw [root_getElem?_eq 922 (by unfold codeLen; omega)]; rfl
theorem dec_923 : (image.code[923]?).bind decodeInstruction = some (.base (.ADDI .x18 .x18 (0 : BitVec 12))) := by rw [root_getElem?_eq 923 (by unfold codeLen; omega)]; rfl
theorem dec_924 : (image.code[924]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 924 (by unfold codeLen; omega)]; rfl
theorem dec_925 : (image.code[925]?).bind decodeInstruction = some (.base (.JAL .x1 (2094056 : BitVec 21))) := by rw [root_getElem?_eq 925 (by unfold codeLen; omega)]; rfl
theorem dec_926 : (image.code[926]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 926 (by unfold codeLen; omega)]; rfl
theorem dec_927 : (image.code[927]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 927 (by unfold codeLen; omega)]; rfl
theorem dec_928 : (image.code[928]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 928 (by unfold codeLen; omega)]; rfl
theorem dec_929 : (image.code[929]?).bind decodeInstruction = some (.base (.JAL .x0 (2096948 : BitVec 21))) := by rw [root_getElem?_eq 929 (by unfold codeLen; omega)]; rfl
theorem dec_930 : (image.code[930]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 930 (by unfold codeLen; omega)]; rfl
theorem dec_931 : (image.code[931]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 931 (by unfold codeLen; omega)]; rfl
theorem dec_932 : (image.code[932]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (116 : BitVec 13))) := by rw [root_getElem?_eq 932 (by unfold codeLen; omega)]; rfl
theorem dec_933 : (image.code[933]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 933 (by unfold codeLen; omega)]; rfl
theorem dec_934 : (image.code[934]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 934 (by unfold codeLen; omega)]; rfl
theorem dec_935 : (image.code[935]?).bind decodeInstruction = some (.base (.JAL .x1 (2093776 : BitVec 21))) := by rw [root_getElem?_eq 935 (by unfold codeLen; omega)]; rfl
theorem dec_936 : (image.code[936]?).bind decodeInstruction = some (.base (.ADDI .x6 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 936 (by unfold codeLen; omega)]; rfl
theorem dec_937 : (image.code[937]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (72 : BitVec 12))) := by rw [root_getElem?_eq 937 (by unfold codeLen; omega)]; rfl
theorem dec_938 : (image.code[938]?).bind decodeInstruction = some (.base (.ADD .x10 .x6 .x7)) := by rw [root_getElem?_eq 938 (by unfold codeLen; omega)]; rfl
theorem dec_939 : (image.code[939]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 939 (by unfold codeLen; omega)]; rfl
theorem dec_940 : (image.code[940]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 940 (by unfold codeLen; omega)]; rfl
theorem dec_941 : (image.code[941]?).bind decodeInstruction = some (.base (.ADD .x11 .x24 .x5)) := by rw [root_getElem?_eq 941 (by unfold codeLen; omega)]; rfl
theorem dec_942 : (image.code[942]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 942 (by unfold codeLen; omega)]; rfl
theorem dec_943 : (image.code[943]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (19 : BitVec 12))) := by rw [root_getElem?_eq 943 (by unfold codeLen; omega)]; rfl
theorem dec_944 : (image.code[944]?).bind decodeInstruction = some (.base (.JAL .x1 (2096468 : BitVec 21))) := by rw [root_getElem?_eq 944 (by unfold codeLen; omega)]; rfl
theorem dec_945 : (image.code[945]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (224 : BitVec 12))) := by rw [root_getElem?_eq 945 (by unfold codeLen; omega)]; rfl
theorem dec_946 : (image.code[946]?).bind decodeInstruction = some (.base (.ADDI .x11 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 946 (by unfold codeLen; omega)]; rfl
theorem dec_947 : (image.code[947]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 947 (by unfold codeLen; omega)]; rfl
theorem dec_948 : (image.code[948]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 948 (by unfold codeLen; omega)]; rfl
theorem dec_949 : (image.code[949]?).bind decodeInstruction = some (.base (.ADD .x12 .x23 .x5)) := by rw [root_getElem?_eq 949 (by unfold codeLen; omega)]; rfl
theorem dec_950 : (image.code[950]?).bind decodeInstruction = some (.base (.ADDI .x9 .x0 (12 : BitVec 12))) := by rw [root_getElem?_eq 950 (by unfold codeLen; omega)]; rfl
theorem dec_951 : (image.code[951]?).bind decodeInstruction = some (.base (.ADDI .x18 .x0 (96 : BitVec 12))) := by rw [root_getElem?_eq 951 (by unfold codeLen; omega)]; rfl
theorem dec_952 : (image.code[952]?).bind decodeInstruction = some (.base (.JAL .x1 (2095388 : BitVec 21))) := by rw [root_getElem?_eq 952 (by unfold codeLen; omega)]; rfl
theorem dec_953 : (image.code[953]?).bind decodeInstruction = some (.base (.ADDI .x18 .x0 (112 : BitVec 12))) := by rw [root_getElem?_eq 953 (by unfold codeLen; omega)]; rfl
theorem dec_954 : (image.code[954]?).bind decodeInstruction = some (.base (.ADDI .x9 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 954 (by unfold codeLen; omega)]; rfl
theorem dec_955 : (image.code[955]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 955 (by unfold codeLen; omega)]; rfl
theorem dec_956 : (image.code[956]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 956 (by unfold codeLen; omega)]; rfl
theorem dec_957 : (image.code[957]?).bind decodeInstruction = some (.base (.ADD .x10 .x25 .x5)) := by rw [root_getElem?_eq 957 (by unfold codeLen; omega)]; rfl
theorem dec_958 : (image.code[958]?).bind decodeInstruction = some (.base (.ADDI .x11 .x22 (224 : BitVec 12))) := by rw [root_getElem?_eq 958 (by unfold codeLen; omega)]; rfl
theorem dec_959 : (image.code[959]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 959 (by unfold codeLen; omega)]; rfl
theorem dec_960 : (image.code[960]?).bind decodeInstruction = some (.base (.JAL .x1 (2093708 : BitVec 21))) := by rw [root_getElem?_eq 960 (by unfold codeLen; omega)]; rfl
theorem dec_961 : (image.code[961]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 961 (by unfold codeLen; omega)]; rfl
theorem dec_962 : (image.code[962]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 962 (by unfold codeLen; omega)]; rfl
theorem dec_963 : (image.code[963]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (72 : BitVec 12))) := by rw [root_getElem?_eq 963 (by unfold codeLen; omega)]; rfl
theorem dec_964 : (image.code[964]?).bind decodeInstruction = some (.base (.JAL .x0 (2096708 : BitVec 21))) := by rw [root_getElem?_eq 964 (by unfold codeLen; omega)]; rfl
theorem dec_965 : (image.code[965]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (8 : BitVec 12))) := by rw [root_getElem?_eq 965 (by unfold codeLen; omega)]; rfl
theorem dec_966 : (image.code[966]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 966 (by unfold codeLen; omega)]; rfl
theorem dec_967 : (image.code[967]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 967 (by unfold codeLen; omega)]; rfl
theorem dec_968 : (image.code[968]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 968 (by unfold codeLen; omega)]; rfl
theorem dec_969 : (image.code[969]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 969 (by unfold codeLen; omega)]; rfl
theorem dec_970 : (image.code[970]?).bind decodeInstruction = some (.base (.JAL .x1 (2096440 : BitVec 21))) := by rw [root_getElem?_eq 970 (by unfold codeLen; omega)]; rfl
theorem dec_971 : (image.code[971]?).bind decodeInstruction = some (.base (.ADDI .x10 .x23 (0 : BitVec 12))) := by rw [root_getElem?_eq 971 (by unfold codeLen; omega)]; rfl
theorem dec_972 : (image.code[972]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 972 (by unfold codeLen; omega)]; rfl
theorem dec_973 : (image.code[973]?).bind decodeInstruction = some (.base (.JAL .x1 (2093624 : BitVec 21))) := by rw [root_getElem?_eq 973 (by unfold codeLen; omega)]; rfl
theorem dec_974 : (image.code[974]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (72 : BitVec 12))) := by rw [root_getElem?_eq 974 (by unfold codeLen; omega)]; rfl
theorem dec_975 : (image.code[975]?).bind decodeInstruction = some (.base (.ADD .x10 .x23 .x5)) := by rw [root_getElem?_eq 975 (by unfold codeLen; omega)]; rfl
theorem dec_976 : (image.code[976]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 976 (by unfold codeLen; omega)]; rfl
theorem dec_977 : (image.code[977]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 977 (by unfold codeLen; omega)]; rfl
theorem dec_978 : (image.code[978]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 978 (by unfold codeLen; omega)]; rfl
theorem dec_979 : (image.code[979]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (5 : BitVec 12))) := by rw [root_getElem?_eq 979 (by unfold codeLen; omega)]; rfl
theorem dec_980 : (image.code[980]?).bind decodeInstruction = some (.base (.JAL .x1 (2093628 : BitVec 21))) := by rw [root_getElem?_eq 980 (by unfold codeLen; omega)]; rfl
theorem dec_981 : (image.code[981]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 981 (by unfold codeLen; omega)]; rfl
theorem dec_982 : (image.code[982]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 982 (by unfold codeLen; omega)]; rfl
theorem dec_983 : (image.code[983]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 983 (by unfold codeLen; omega)]; rfl
theorem dec_984 : (image.code[984]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (1340 : BitVec 13))) := by rw [root_getElem?_eq 984 (by unfold codeLen; omega)]; rfl
theorem dec_985 : (image.code[985]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 985 (by unfold codeLen; omega)]; rfl
theorem dec_986 : (image.code[986]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (88 : BitVec 12))) := by rw [root_getElem?_eq 986 (by unfold codeLen; omega)]; rfl
theorem dec_987 : (image.code[987]?).bind decodeInstruction = some (.base (.JAL .x1 (2096604 : BitVec 21))) := by rw [root_getElem?_eq 987 (by unfold codeLen; omega)]; rfl
theorem dec_988 : (image.code[988]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 988 (by unfold codeLen; omega)]; rfl
theorem dec_989 : (image.code[989]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 989 (by unfold codeLen; omega)]; rfl
theorem dec_990 : (image.code[990]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 990 (by unfold codeLen; omega)]; rfl
theorem dec_991 : (image.code[991]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (68 : BitVec 13))) := by rw [root_getElem?_eq 991 (by unfold codeLen; omega)]; rfl
theorem dec_992 : (image.code[992]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (56 : BitVec 12))) := by rw [root_getElem?_eq 992 (by unfold codeLen; omega)]; rfl
theorem dec_993 : (image.code[993]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x6)) := by rw [root_getElem?_eq 993 (by unfold codeLen; omega)]; rfl
theorem dec_994 : (image.code[994]?).bind decodeInstruction = some (.base (.ADD .x10 .x20 .x6)) := by rw [root_getElem?_eq 994 (by unfold codeLen; omega)]; rfl
theorem dec_995 : (image.code[995]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 995 (by unfold codeLen; omega)]; rfl
theorem dec_996 : (image.code[996]?).bind decodeInstruction = some (.base (.MUL .x7 .x7 .x27)) := by rw [root_getElem?_eq 996 (by unfold codeLen; omega)]; rfl
theorem dec_997 : (image.code[997]?).bind decodeInstruction = some (.base (.ADD .x7 .x19 .x7)) := by rw [root_getElem?_eq 997 (by unfold codeLen; omega)]; rfl
theorem dec_998 : (image.code[998]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 998 (by unfold codeLen; omega)]; rfl
theorem dec_999 : (image.code[999]?).bind decodeInstruction = some (.base (.MUL .x28 .x5 .x28)) := by rw [root_getElem?_eq 999 (by unfold codeLen; omega)]; rfl

end HermiteSVP.Gen
