import Submission.Blichfeldt1914

section _mod_Submission_Fetch1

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
theorem dec_802 : (image.code[802]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (19 : BitVec 12))) := by rw [root_getElem?_eq 802 (by unfold codeLen; omega)]; rfl
theorem dec_803 : (image.code[803]?).bind decodeInstruction = some (.base (.JAL .x1 (2094304 : BitVec 21))) := by rw [root_getElem?_eq 803 (by unfold codeLen; omega)]; rfl
theorem dec_804 : (image.code[804]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 804 (by unfold codeLen; omega)]; rfl
theorem dec_805 : (image.code[805]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 805 (by unfold codeLen; omega)]; rfl
theorem dec_806 : (image.code[806]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 806 (by unfold codeLen; omega)]; rfl
theorem dec_807 : (image.code[807]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (136 : BitVec 13))) := by rw [root_getElem?_eq 807 (by unfold codeLen; omega)]; rfl
theorem dec_808 : (image.code[808]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (72 : BitVec 12))) := by rw [root_getElem?_eq 808 (by unfold codeLen; omega)]; rfl
theorem dec_809 : (image.code[809]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x6)) := by rw [root_getElem?_eq 809 (by unfold codeLen; omega)]; rfl
theorem dec_810 : (image.code[810]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (216 : BitVec 12))) := by rw [root_getElem?_eq 810 (by unfold codeLen; omega)]; rfl
theorem dec_811 : (image.code[811]?).bind decodeInstruction = some (.base (.ADD .x11 .x7 .x6)) := by rw [root_getElem?_eq 811 (by unfold codeLen; omega)]; rfl
theorem dec_812 : (image.code[812]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (224 : BitVec 12))) := by rw [root_getElem?_eq 812 (by unfold codeLen; omega)]; rfl
theorem dec_813 : (image.code[813]?).bind decodeInstruction = some (.base (.ADD .x12 .x7 .x6)) := by rw [root_getElem?_eq 813 (by unfold codeLen; omega)]; rfl
theorem dec_814 : (image.code[814]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 814 (by unfold codeLen; omega)]; rfl
theorem dec_815 : (image.code[815]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 815 (by unfold codeLen; omega)]; rfl
theorem dec_816 : (image.code[816]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 816 (by unfold codeLen; omega)]; rfl
theorem dec_817 : (image.code[817]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 817 (by unfold codeLen; omega)]; rfl
theorem dec_818 : (image.code[818]?).bind decodeInstruction = some (.base (.ADDI .x18 .x0 (72 : BitVec 12))) := by rw [root_getElem?_eq 818 (by unfold codeLen; omega)]; rfl
theorem dec_819 : (image.code[819]?).bind decodeInstruction = some (.base (.JAL .x1 (2094952 : BitVec 21))) := by rw [root_getElem?_eq 819 (by unfold codeLen; omega)]; rfl
theorem dec_820 : (image.code[820]?).bind decodeInstruction = some (.base (.SLLI .x18 .x9 (3 : BitVec 6))) := by rw [root_getElem?_eq 820 (by unfold codeLen; omega)]; rfl
theorem dec_821 : (image.code[821]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 821 (by unfold codeLen; omega)]; rfl
theorem dec_822 : (image.code[822]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 822 (by unfold codeLen; omega)]; rfl
theorem dec_823 : (image.code[823]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 823 (by unfold codeLen; omega)]; rfl
theorem dec_824 : (image.code[824]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 824 (by unfold codeLen; omega)]; rfl
theorem dec_825 : (image.code[825]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (18 : BitVec 12))) := by rw [root_getElem?_eq 825 (by unfold codeLen; omega)]; rfl
theorem dec_826 : (image.code[826]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (19 : BitVec 12))) := by rw [root_getElem?_eq 826 (by unfold codeLen; omega)]; rfl
theorem dec_827 : (image.code[827]?).bind decodeInstruction = some (.base (.JAL .x1 (2096936 : BitVec 21))) := by rw [root_getElem?_eq 827 (by unfold codeLen; omega)]; rfl
theorem dec_828 : (image.code[828]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 828 (by unfold codeLen; omega)]; rfl
theorem dec_829 : (image.code[829]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 829 (by unfold codeLen; omega)]; rfl
theorem dec_830 : (image.code[830]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 830 (by unfold codeLen; omega)]; rfl
theorem dec_831 : (image.code[831]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 831 (by unfold codeLen; omega)]; rfl
theorem dec_832 : (image.code[832]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 832 (by unfold codeLen; omega)]; rfl
theorem dec_833 : (image.code[833]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 833 (by unfold codeLen; omega)]; rfl
theorem dec_834 : (image.code[834]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 834 (by unfold codeLen; omega)]; rfl
theorem dec_835 : (image.code[835]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (19 : BitVec 12))) := by rw [root_getElem?_eq 835 (by unfold codeLen; omega)]; rfl
theorem dec_836 : (image.code[836]?).bind decodeInstruction = some (.base (.JAL .x1 (2094340 : BitVec 21))) := by rw [root_getElem?_eq 836 (by unfold codeLen; omega)]; rfl
theorem dec_837 : (image.code[837]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 837 (by unfold codeLen; omega)]; rfl
theorem dec_838 : (image.code[838]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 838 (by unfold codeLen; omega)]; rfl
theorem dec_839 : (image.code[839]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 839 (by unfold codeLen; omega)]; rfl
theorem dec_840 : (image.code[840]?).bind decodeInstruction = some (.base (.JAL .x0 (2097016 : BitVec 21))) := by rw [root_getElem?_eq 840 (by unfold codeLen; omega)]; rfl
theorem dec_841 : (image.code[841]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 841 (by unfold codeLen; omega)]; rfl
theorem dec_842 : (image.code[842]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 842 (by unfold codeLen; omega)]; rfl
theorem dec_843 : (image.code[843]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 843 (by unfold codeLen; omega)]; rfl
theorem dec_844 : (image.code[844]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 844 (by unfold codeLen; omega)]; rfl
theorem dec_845 : (image.code[845]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (19 : BitVec 12))) := by rw [root_getElem?_eq 845 (by unfold codeLen; omega)]; rfl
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
theorem dec_864 : (image.code[864]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (39 : BitVec 12))) := by rw [root_getElem?_eq 864 (by unfold codeLen; omega)]; rfl
theorem dec_865 : (image.code[865]?).bind decodeInstruction = some (.base (.JAL .x1 (2094056 : BitVec 21))) := by rw [root_getElem?_eq 865 (by unfold codeLen; omega)]; rfl
theorem dec_866 : (image.code[866]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 866 (by unfold codeLen; omega)]; rfl
theorem dec_867 : (image.code[867]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 867 (by unfold codeLen; omega)]; rfl
theorem dec_868 : (image.code[868]?).bind decodeInstruction = some (.base (.ADD .x5 .x24 .x5)) := by rw [root_getElem?_eq 868 (by unfold codeLen; omega)]; rfl
theorem dec_869 : (image.code[869]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (312 : BitVec 12))) := by rw [root_getElem?_eq 869 (by unfold codeLen; omega)]; rfl
theorem dec_870 : (image.code[870]?).bind decodeInstruction = some (.base (.ADD .x10 .x5 .x6)) := by rw [root_getElem?_eq 870 (by unfold codeLen; omega)]; rfl
theorem dec_871 : (image.code[871]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 871 (by unfold codeLen; omega)]; rfl
theorem dec_872 : (image.code[872]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 872 (by unfold codeLen; omega)]; rfl
theorem dec_873 : (image.code[873]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 873 (by unfold codeLen; omega)]; rfl
theorem dec_874 : (image.code[874]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (44 : BitVec 12))) := by rw [root_getElem?_eq 874 (by unfold codeLen; omega)]; rfl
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
theorem dec_887 : (image.code[887]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (320 : BitVec 12))) := by rw [root_getElem?_eq 887 (by unfold codeLen; omega)]; rfl
theorem dec_888 : (image.code[888]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x11)) := by rw [root_getElem?_eq 888 (by unfold codeLen; omega)]; rfl
theorem dec_889 : (image.code[889]?).bind decodeInstruction = some (.base (.ADD .x11 .x26 .x28)) := by rw [root_getElem?_eq 889 (by unfold codeLen; omega)]; rfl
theorem dec_890 : (image.code[890]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 890 (by unfold codeLen; omega)]; rfl
theorem dec_891 : (image.code[891]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 891 (by unfold codeLen; omega)]; rfl
theorem dec_892 : (image.code[892]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 892 (by unfold codeLen; omega)]; rfl
theorem dec_893 : (image.code[893]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (40 : BitVec 12))) := by rw [root_getElem?_eq 893 (by unfold codeLen; omega)]; rfl
theorem dec_894 : (image.code[894]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 894 (by unfold codeLen; omega)]; rfl
theorem dec_895 : (image.code[895]?).bind decodeInstruction = some (.base (.JAL .x1 (2096664 : BitVec 21))) := by rw [root_getElem?_eq 895 (by unfold codeLen; omega)]; rfl
theorem dec_896 : (image.code[896]?).bind decodeInstruction = some (.base (.JAL .x0 (32 : BitVec 21))) := by rw [root_getElem?_eq 896 (by unfold codeLen; omega)]; rfl
theorem dec_897 : (image.code[897]?).bind decodeInstruction = some (.base (.MUL .x28 .x5 .x18)) := by rw [root_getElem?_eq 897 (by unfold codeLen; omega)]; rfl
theorem dec_898 : (image.code[898]?).bind decodeInstruction = some (.base (.ADD .x11 .x25 .x28)) := by rw [root_getElem?_eq 898 (by unfold codeLen; omega)]; rfl
theorem dec_899 : (image.code[899]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 899 (by unfold codeLen; omega)]; rfl
theorem dec_900 : (image.code[900]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 900 (by unfold codeLen; omega)]; rfl
theorem dec_901 : (image.code[901]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 901 (by unfold codeLen; omega)]; rfl
theorem dec_902 : (image.code[902]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 902 (by unfold codeLen; omega)]; rfl
theorem dec_903 : (image.code[903]?).bind decodeInstruction = some (.base (.JAL .x1 (2093936 : BitVec 21))) := by rw [root_getElem?_eq 903 (by unfold codeLen; omega)]; rfl
theorem dec_904 : (image.code[904]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 904 (by unfold codeLen; omega)]; rfl
theorem dec_905 : (image.code[905]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 905 (by unfold codeLen; omega)]; rfl
theorem dec_906 : (image.code[906]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 906 (by unfold codeLen; omega)]; rfl
theorem dec_907 : (image.code[907]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 907 (by unfold codeLen; omega)]; rfl
theorem dec_908 : (image.code[908]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 908 (by unfold codeLen; omega)]; rfl
theorem dec_909 : (image.code[909]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 909 (by unfold codeLen; omega)]; rfl
theorem dec_910 : (image.code[910]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 910 (by unfold codeLen; omega)]; rfl
theorem dec_911 : (image.code[911]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 911 (by unfold codeLen; omega)]; rfl
theorem dec_912 : (image.code[912]?).bind decodeInstruction = some (.base (.ADD .x12 .x24 .x5)) := by rw [root_getElem?_eq 912 (by unfold codeLen; omega)]; rfl
theorem dec_913 : (image.code[913]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 913 (by unfold codeLen; omega)]; rfl
theorem dec_914 : (image.code[914]?).bind decodeInstruction = some (.base (.JAL .x1 (2094572 : BitVec 21))) := by rw [root_getElem?_eq 914 (by unfold codeLen; omega)]; rfl
theorem dec_915 : (image.code[915]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 915 (by unfold codeLen; omega)]; rfl
theorem dec_916 : (image.code[916]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 916 (by unfold codeLen; omega)]; rfl
theorem dec_917 : (image.code[917]?).bind decodeInstruction = some (.base (.ADD .x10 .x24 .x5)) := by rw [root_getElem?_eq 917 (by unfold codeLen; omega)]; rfl
theorem dec_918 : (image.code[918]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 918 (by unfold codeLen; omega)]; rfl
theorem dec_919 : (image.code[919]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 919 (by unfold codeLen; omega)]; rfl
theorem dec_920 : (image.code[920]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 920 (by unfold codeLen; omega)]; rfl
theorem dec_921 : (image.code[921]?).bind decodeInstruction = some (.base (.ADD .x6 .x22 .x6)) := by rw [root_getElem?_eq 921 (by unfold codeLen; omega)]; rfl
theorem dec_922 : (image.code[922]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (312 : BitVec 12))) := by rw [root_getElem?_eq 922 (by unfold codeLen; omega)]; rfl
theorem dec_923 : (image.code[923]?).bind decodeInstruction = some (.base (.ADD .x12 .x6 .x7)) := by rw [root_getElem?_eq 923 (by unfold codeLen; omega)]; rfl
theorem dec_924 : (image.code[924]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 924 (by unfold codeLen; omega)]; rfl
theorem dec_925 : (image.code[925]?).bind decodeInstruction = some (.base (.JAL .x1 (2094056 : BitVec 21))) := by rw [root_getElem?_eq 925 (by unfold codeLen; omega)]; rfl
theorem dec_926 : (image.code[926]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 926 (by unfold codeLen; omega)]; rfl
theorem dec_927 : (image.code[927]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 927 (by unfold codeLen; omega)]; rfl
theorem dec_928 : (image.code[928]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 928 (by unfold codeLen; omega)]; rfl
theorem dec_929 : (image.code[929]?).bind decodeInstruction = some (.base (.JAL .x0 (2096948 : BitVec 21))) := by rw [root_getElem?_eq 929 (by unfold codeLen; omega)]; rfl
theorem dec_930 : (image.code[930]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 930 (by unfold codeLen; omega)]; rfl
theorem dec_931 : (image.code[931]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 931 (by unfold codeLen; omega)]; rfl
theorem dec_932 : (image.code[932]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (116 : BitVec 13))) := by rw [root_getElem?_eq 932 (by unfold codeLen; omega)]; rfl
theorem dec_933 : (image.code[933]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 933 (by unfold codeLen; omega)]; rfl
theorem dec_934 : (image.code[934]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (39 : BitVec 12))) := by rw [root_getElem?_eq 934 (by unfold codeLen; omega)]; rfl
theorem dec_935 : (image.code[935]?).bind decodeInstruction = some (.base (.JAL .x1 (2093776 : BitVec 21))) := by rw [root_getElem?_eq 935 (by unfold codeLen; omega)]; rfl
theorem dec_936 : (image.code[936]?).bind decodeInstruction = some (.base (.ADDI .x6 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 936 (by unfold codeLen; omega)]; rfl
theorem dec_937 : (image.code[937]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (312 : BitVec 12))) := by rw [root_getElem?_eq 937 (by unfold codeLen; omega)]; rfl
theorem dec_938 : (image.code[938]?).bind decodeInstruction = some (.base (.ADD .x10 .x6 .x7)) := by rw [root_getElem?_eq 938 (by unfold codeLen; omega)]; rfl
theorem dec_939 : (image.code[939]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 939 (by unfold codeLen; omega)]; rfl
theorem dec_940 : (image.code[940]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 940 (by unfold codeLen; omega)]; rfl
theorem dec_941 : (image.code[941]?).bind decodeInstruction = some (.base (.ADD .x11 .x24 .x5)) := by rw [root_getElem?_eq 941 (by unfold codeLen; omega)]; rfl
theorem dec_942 : (image.code[942]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 942 (by unfold codeLen; omega)]; rfl
theorem dec_943 : (image.code[943]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (127 : BitVec 12))) := by rw [root_getElem?_eq 943 (by unfold codeLen; omega)]; rfl
theorem dec_944 : (image.code[944]?).bind decodeInstruction = some (.base (.JAL .x1 (2096468 : BitVec 21))) := by rw [root_getElem?_eq 944 (by unfold codeLen; omega)]; rfl
theorem dec_945 : (image.code[945]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 945 (by unfold codeLen; omega)]; rfl
theorem dec_946 : (image.code[946]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 946 (by unfold codeLen; omega)]; rfl
theorem dec_947 : (image.code[947]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 947 (by unfold codeLen; omega)]; rfl
theorem dec_948 : (image.code[948]?).bind decodeInstruction = some (.base (.ADDI .x11 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 948 (by unfold codeLen; omega)]; rfl
theorem dec_949 : (image.code[949]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 949 (by unfold codeLen; omega)]; rfl
theorem dec_950 : (image.code[950]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 950 (by unfold codeLen; omega)]; rfl
theorem dec_951 : (image.code[951]?).bind decodeInstruction = some (.base (.ADD .x12 .x23 .x5)) := by rw [root_getElem?_eq 951 (by unfold codeLen; omega)]; rfl
theorem dec_952 : (image.code[952]?).bind decodeInstruction = some (.base (.JAL .x1 (2095388 : BitVec 21))) := by rw [root_getElem?_eq 952 (by unfold codeLen; omega)]; rfl
theorem dec_953 : (image.code[953]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 953 (by unfold codeLen; omega)]; rfl
theorem dec_954 : (image.code[954]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 954 (by unfold codeLen; omega)]; rfl
theorem dec_955 : (image.code[955]?).bind decodeInstruction = some (.base (.ADD .x10 .x25 .x5)) := by rw [root_getElem?_eq 955 (by unfold codeLen; omega)]; rfl
theorem dec_956 : (image.code[956]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 956 (by unfold codeLen; omega)]; rfl
theorem dec_957 : (image.code[957]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 957 (by unfold codeLen; omega)]; rfl
theorem dec_958 : (image.code[958]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 958 (by unfold codeLen; omega)]; rfl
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
theorem dec_972 : (image.code[972]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (39 : BitVec 12))) := by rw [root_getElem?_eq 972 (by unfold codeLen; omega)]; rfl
theorem dec_973 : (image.code[973]?).bind decodeInstruction = some (.base (.JAL .x1 (2093624 : BitVec 21))) := by rw [root_getElem?_eq 973 (by unfold codeLen; omega)]; rfl
theorem dec_974 : (image.code[974]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (312 : BitVec 12))) := by rw [root_getElem?_eq 974 (by unfold codeLen; omega)]; rfl
theorem dec_975 : (image.code[975]?).bind decodeInstruction = some (.base (.ADD .x10 .x23 .x5)) := by rw [root_getElem?_eq 975 (by unfold codeLen; omega)]; rfl
theorem dec_976 : (image.code[976]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 976 (by unfold codeLen; omega)]; rfl
theorem dec_977 : (image.code[977]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 977 (by unfold codeLen; omega)]; rfl
theorem dec_978 : (image.code[978]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 978 (by unfold codeLen; omega)]; rfl
theorem dec_979 : (image.code[979]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (44 : BitVec 12))) := by rw [root_getElem?_eq 979 (by unfold codeLen; omega)]; rfl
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
theorem dec_992 : (image.code[992]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (240 : BitVec 12))) := by rw [root_getElem?_eq 992 (by unfold codeLen; omega)]; rfl
theorem dec_993 : (image.code[993]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x6)) := by rw [root_getElem?_eq 993 (by unfold codeLen; omega)]; rfl
theorem dec_994 : (image.code[994]?).bind decodeInstruction = some (.base (.ADD .x10 .x20 .x6)) := by rw [root_getElem?_eq 994 (by unfold codeLen; omega)]; rfl
theorem dec_995 : (image.code[995]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 995 (by unfold codeLen; omega)]; rfl
theorem dec_996 : (image.code[996]?).bind decodeInstruction = some (.base (.MUL .x7 .x7 .x27)) := by rw [root_getElem?_eq 996 (by unfold codeLen; omega)]; rfl
theorem dec_997 : (image.code[997]?).bind decodeInstruction = some (.base (.ADD .x7 .x19 .x7)) := by rw [root_getElem?_eq 997 (by unfold codeLen; omega)]; rfl
theorem dec_998 : (image.code[998]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (72 : BitVec 12))) := by rw [root_getElem?_eq 998 (by unfold codeLen; omega)]; rfl
theorem dec_999 : (image.code[999]?).bind decodeInstruction = some (.base (.MUL .x28 .x5 .x28)) := by rw [root_getElem?_eq 999 (by unfold codeLen; omega)]; rfl

end HermiteSVP.Gen

end _mod_Submission_Fetch1

section _mod_Submission_Fetch2

/-! Decoded RV64IM instruction lemmas [1000..1499]. -/
namespace HermiteSVP.Gen
open Riscv RiscvZkvm.Rv64

theorem dec_1000 : (image.code[1000]?).bind decodeInstruction = some (.base (.ADD .x11 .x7 .x28)) := by rw [root_getElem?_eq 1000 (by unfold codeLen; omega)]; rfl
theorem dec_1001 : (image.code[1001]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 1001 (by unfold codeLen; omega)]; rfl
theorem dec_1002 : (image.code[1002]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (30 : BitVec 12))) := by rw [root_getElem?_eq 1002 (by unfold codeLen; omega)]; rfl
theorem dec_1003 : (image.code[1003]?).bind decodeInstruction = some (.base (.JAL .x1 (2096232 : BitVec 21))) := by rw [root_getElem?_eq 1003 (by unfold codeLen; omega)]; rfl
theorem dec_1004 : (image.code[1004]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 1004 (by unfold codeLen; omega)]; rfl
theorem dec_1005 : (image.code[1005]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1005 (by unfold codeLen; omega)]; rfl
theorem dec_1006 : (image.code[1006]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 1006 (by unfold codeLen; omega)]; rfl
theorem dec_1007 : (image.code[1007]?).bind decodeInstruction = some (.base (.JAL .x0 (2097084 : BitVec 21))) := by rw [root_getElem?_eq 1007 (by unfold codeLen; omega)]; rfl
theorem dec_1008 : (image.code[1008]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1008 (by unfold codeLen; omega)]; rfl
theorem dec_1009 : (image.code[1009]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1009 (by unfold codeLen; omega)]; rfl
theorem dec_1010 : (image.code[1010]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (72 : BitVec 12))) := by rw [root_getElem?_eq 1010 (by unfold codeLen; omega)]; rfl
theorem dec_1011 : (image.code[1011]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 1011 (by unfold codeLen; omega)]; rfl
theorem dec_1012 : (image.code[1012]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (520 : BitVec 13))) := by rw [root_getElem?_eq 1012 (by unfold codeLen; omega)]; rfl
theorem dec_1013 : (image.code[1013]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x18)) := by rw [root_getElem?_eq 1013 (by unfold codeLen; omega)]; rfl
theorem dec_1014 : (image.code[1014]?).bind decodeInstruction = some (.base (.ADD .x6 .x25 .x6)) := by rw [root_getElem?_eq 1014 (by unfold codeLen; omega)]; rfl
theorem dec_1015 : (image.code[1015]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1015 (by unfold codeLen; omega)]; rfl
theorem dec_1016 : (image.code[1016]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1016 (by unfold codeLen; omega)]; rfl
theorem dec_1017 : (image.code[1017]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1017 (by unfold codeLen; omega)]; rfl
theorem dec_1018 : (image.code[1018]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (312 : BitVec 12))) := by rw [root_getElem?_eq 1018 (by unfold codeLen; omega)]; rfl
theorem dec_1019 : (image.code[1019]?).bind decodeInstruction = some (.base (.ADD .x11 .x6 .x7)) := by rw [root_getElem?_eq 1019 (by unfold codeLen; omega)]; rfl
theorem dec_1020 : (image.code[1020]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (44 : BitVec 12))) := by rw [root_getElem?_eq 1020 (by unfold codeLen; omega)]; rfl
theorem dec_1021 : (image.code[1021]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1021 (by unfold codeLen; omega)]; rfl
theorem dec_1022 : (image.code[1022]?).bind decodeInstruction = some (.base (.JAL .x1 (2096156 : BitVec 21))) := by rw [root_getElem?_eq 1022 (by unfold codeLen; omega)]; rfl
theorem dec_1023 : (image.code[1023]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 1023 (by unfold codeLen; omega)]; rfl
theorem dec_1024 : (image.code[1024]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x18)) := by rw [root_getElem?_eq 1024 (by unfold codeLen; omega)]; rfl
theorem dec_1025 : (image.code[1025]?).bind decodeInstruction = some (.base (.ADD .x6 .x25 .x6)) := by rw [root_getElem?_eq 1025 (by unfold codeLen; omega)]; rfl
theorem dec_1026 : (image.code[1026]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (304 : BitVec 12))) := by rw [root_getElem?_eq 1026 (by unfold codeLen; omega)]; rfl
theorem dec_1027 : (image.code[1027]?).bind decodeInstruction = some (.base (.ADD .x6 .x6 .x7)) := by rw [root_getElem?_eq 1027 (by unfold codeLen; omega)]; rfl
theorem dec_1028 : (image.code[1028]?).bind decodeInstruction = some (.base (.LD .x7 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 1028 (by unfold codeLen; omega)]; rfl
theorem dec_1029 : (image.code[1029]?).bind decodeInstruction = some (.base (.BGE .x7 .x0 (40 : BitVec 13))) := by rw [root_getElem?_eq 1029 (by unfold codeLen; omega)]; rfl
theorem dec_1030 : (image.code[1030]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1030 (by unfold codeLen; omega)]; rfl
theorem dec_1031 : (image.code[1031]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1031 (by unfold codeLen; omega)]; rfl
theorem dec_1032 : (image.code[1032]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1032 (by unfold codeLen; omega)]; rfl
theorem dec_1033 : (image.code[1033]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1033 (by unfold codeLen; omega)]; rfl
theorem dec_1034 : (image.code[1034]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (20 : BitVec 12))) := by rw [root_getElem?_eq 1034 (by unfold codeLen; omega)]; rfl
theorem dec_1035 : (image.code[1035]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1035 (by unfold codeLen; omega)]; rfl
theorem dec_1036 : (image.code[1036]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1036 (by unfold codeLen; omega)]; rfl
theorem dec_1037 : (image.code[1037]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1037 (by unfold codeLen; omega)]; rfl
theorem dec_1038 : (image.code[1038]?).bind decodeInstruction = some (.base (.JAL .x1 (2093532 : BitVec 21))) := by rw [root_getElem?_eq 1038 (by unfold codeLen; omega)]; rfl
theorem dec_1039 : (image.code[1039]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1039 (by unfold codeLen; omega)]; rfl
theorem dec_1040 : (image.code[1040]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1040 (by unfold codeLen; omega)]; rfl
theorem dec_1041 : (image.code[1041]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1041 (by unfold codeLen; omega)]; rfl
theorem dec_1042 : (image.code[1042]?).bind decodeInstruction = some (.base (.ADDI .x11 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1042 (by unfold codeLen; omega)]; rfl
theorem dec_1043 : (image.code[1043]?).bind decodeInstruction = some (.base (.JAL .x1 (2093656 : BitVec 21))) := by rw [root_getElem?_eq 1043 (by unfold codeLen; omega)]; rfl
theorem dec_1044 : (image.code[1044]?).bind decodeInstruction = some (.base (.BNE .x10 .x0 (376 : BitVec 13))) := by rw [root_getElem?_eq 1044 (by unfold codeLen; omega)]; rfl
theorem dec_1045 : (image.code[1045]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (13 : BitVec 12))) := by rw [root_getElem?_eq 1045 (by unfold codeLen; omega)]; rfl
theorem dec_1046 : (image.code[1046]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1046 (by unfold codeLen; omega)]; rfl
theorem dec_1047 : (image.code[1047]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1047 (by unfold codeLen; omega)]; rfl
theorem dec_1048 : (image.code[1048]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1048 (by unfold codeLen; omega)]; rfl
theorem dec_1049 : (image.code[1049]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1049 (by unfold codeLen; omega)]; rfl
theorem dec_1050 : (image.code[1050]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1050 (by unfold codeLen; omega)]; rfl
theorem dec_1051 : (image.code[1051]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (30 : BitVec 12))) := by rw [root_getElem?_eq 1051 (by unfold codeLen; omega)]; rfl
theorem dec_1052 : (image.code[1052]?).bind decodeInstruction = some (.base (.JAL .x1 (2093340 : BitVec 21))) := by rw [root_getElem?_eq 1052 (by unfold codeLen; omega)]; rfl
theorem dec_1053 : (image.code[1053]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1053 (by unfold codeLen; omega)]; rfl
theorem dec_1054 : (image.code[1054]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 1054 (by unfold codeLen; omega)]; rfl
theorem dec_1055 : (image.code[1055]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 1055 (by unfold codeLen; omega)]; rfl
theorem dec_1056 : (image.code[1056]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (160 : BitVec 13))) := by rw [root_getElem?_eq 1056 (by unfold codeLen; omega)]; rfl
theorem dec_1057 : (image.code[1057]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 1057 (by unfold codeLen; omega)]; rfl
theorem dec_1058 : (image.code[1058]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x27)) := by rw [root_getElem?_eq 1058 (by unfold codeLen; omega)]; rfl
theorem dec_1059 : (image.code[1059]?).bind decodeInstruction = some (.base (.ADD .x6 .x19 .x6)) := by rw [root_getElem?_eq 1059 (by unfold codeLen; omega)]; rfl
theorem dec_1060 : (image.code[1060]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (72 : BitVec 12))) := by rw [root_getElem?_eq 1060 (by unfold codeLen; omega)]; rfl
theorem dec_1061 : (image.code[1061]?).bind decodeInstruction = some (.base (.MUL .x7 .x5 .x7)) := by rw [root_getElem?_eq 1061 (by unfold codeLen; omega)]; rfl
theorem dec_1062 : (image.code[1062]?).bind decodeInstruction = some (.base (.ADD .x11 .x6 .x7)) := by rw [root_getElem?_eq 1062 (by unfold codeLen; omega)]; rfl
theorem dec_1063 : (image.code[1063]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1063 (by unfold codeLen; omega)]; rfl
theorem dec_1064 : (image.code[1064]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1064 (by unfold codeLen; omega)]; rfl
theorem dec_1065 : (image.code[1065]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1065 (by unfold codeLen; omega)]; rfl
theorem dec_1066 : (image.code[1066]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 1066 (by unfold codeLen; omega)]; rfl
theorem dec_1067 : (image.code[1067]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (30 : BitVec 12))) := by rw [root_getElem?_eq 1067 (by unfold codeLen; omega)]; rfl
theorem dec_1068 : (image.code[1068]?).bind decodeInstruction = some (.base (.JAL .x1 (2095972 : BitVec 21))) := by rw [root_getElem?_eq 1068 (by unfold codeLen; omega)]; rfl
theorem dec_1069 : (image.code[1069]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1069 (by unfold codeLen; omega)]; rfl
theorem dec_1070 : (image.code[1070]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1070 (by unfold codeLen; omega)]; rfl
theorem dec_1071 : (image.code[1071]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1071 (by unfold codeLen; omega)]; rfl
theorem dec_1072 : (image.code[1072]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (13 : BitVec 12))) := by rw [root_getElem?_eq 1072 (by unfold codeLen; omega)]; rfl
theorem dec_1073 : (image.code[1073]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1073 (by unfold codeLen; omega)]; rfl
theorem dec_1074 : (image.code[1074]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1074 (by unfold codeLen; omega)]; rfl
theorem dec_1075 : (image.code[1075]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1075 (by unfold codeLen; omega)]; rfl
theorem dec_1076 : (image.code[1076]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1076 (by unfold codeLen; omega)]; rfl
theorem dec_1077 : (image.code[1077]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1077 (by unfold codeLen; omega)]; rfl
theorem dec_1078 : (image.code[1078]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (30 : BitVec 12))) := by rw [root_getElem?_eq 1078 (by unfold codeLen; omega)]; rfl
theorem dec_1079 : (image.code[1079]?).bind decodeInstruction = some (.base (.ADDI .x18 .x0 (240 : BitVec 12))) := by rw [root_getElem?_eq 1079 (by unfold codeLen; omega)]; rfl
theorem dec_1080 : (image.code[1080]?).bind decodeInstruction = some (.base (.JAL .x1 (2093908 : BitVec 21))) := by rw [root_getElem?_eq 1080 (by unfold codeLen; omega)]; rfl
theorem dec_1081 : (image.code[1081]?).bind decodeInstruction = some (.base (.SLLI .x18 .x9 (3 : BitVec 6))) := by rw [root_getElem?_eq 1081 (by unfold codeLen; omega)]; rfl
theorem dec_1082 : (image.code[1082]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 1082 (by unfold codeLen; omega)]; rfl
theorem dec_1083 : (image.code[1083]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (240 : BitVec 12))) := by rw [root_getElem?_eq 1083 (by unfold codeLen; omega)]; rfl
theorem dec_1084 : (image.code[1084]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x6)) := by rw [root_getElem?_eq 1084 (by unfold codeLen; omega)]; rfl
theorem dec_1085 : (image.code[1085]?).bind decodeInstruction = some (.base (.ADD .x10 .x20 .x6)) := by rw [root_getElem?_eq 1085 (by unfold codeLen; omega)]; rfl
theorem dec_1086 : (image.code[1086]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1086 (by unfold codeLen; omega)]; rfl
theorem dec_1087 : (image.code[1087]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1087 (by unfold codeLen; omega)]; rfl
theorem dec_1088 : (image.code[1088]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1088 (by unfold codeLen; omega)]; rfl
theorem dec_1089 : (image.code[1089]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1089 (by unfold codeLen; omega)]; rfl
theorem dec_1090 : (image.code[1090]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (30 : BitVec 12))) := by rw [root_getElem?_eq 1090 (by unfold codeLen; omega)]; rfl
theorem dec_1091 : (image.code[1091]?).bind decodeInstruction = some (.base (.JAL .x1 (2093392 : BitVec 21))) := by rw [root_getElem?_eq 1091 (by unfold codeLen; omega)]; rfl
theorem dec_1092 : (image.code[1092]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 1092 (by unfold codeLen; omega)]; rfl
theorem dec_1093 : (image.code[1093]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1093 (by unfold codeLen; omega)]; rfl
theorem dec_1094 : (image.code[1094]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 1094 (by unfold codeLen; omega)]; rfl
theorem dec_1095 : (image.code[1095]?).bind decodeInstruction = some (.base (.JAL .x0 (2096992 : BitVec 21))) := by rw [root_getElem?_eq 1095 (by unfold codeLen; omega)]; rfl
theorem dec_1096 : (image.code[1096]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1096 (by unfold codeLen; omega)]; rfl
theorem dec_1097 : (image.code[1097]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 1097 (by unfold codeLen; omega)]; rfl
theorem dec_1098 : (image.code[1098]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 1098 (by unfold codeLen; omega)]; rfl
theorem dec_1099 : (image.code[1099]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 1099 (by unfold codeLen; omega)]; rfl
theorem dec_1100 : (image.code[1100]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (152 : BitVec 13))) := by rw [root_getElem?_eq 1100 (by unfold codeLen; omega)]; rfl
theorem dec_1101 : (image.code[1101]?).bind decodeInstruction = some (.base (.ADDI .x7 .x6 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1101 (by unfold codeLen; omega)]; rfl
theorem dec_1102 : (image.code[1102]?).bind decodeInstruction = some (.base (.MUL .x7 .x6 .x7)) := by rw [root_getElem?_eq 1102 (by unfold codeLen; omega)]; rfl
theorem dec_1103 : (image.code[1103]?).bind decodeInstruction = some (.base (.SRLI .x7 .x7 (1 : BitVec 6))) := by rw [root_getElem?_eq 1103 (by unfold codeLen; omega)]; rfl
theorem dec_1104 : (image.code[1104]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x5)) := by rw [root_getElem?_eq 1104 (by unfold codeLen; omega)]; rfl
theorem dec_1105 : (image.code[1105]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (320 : BitVec 12))) := by rw [root_getElem?_eq 1105 (by unfold codeLen; omega)]; rfl
theorem dec_1106 : (image.code[1106]?).bind decodeInstruction = some (.base (.MUL .x7 .x7 .x11)) := by rw [root_getElem?_eq 1106 (by unfold codeLen; omega)]; rfl
theorem dec_1107 : (image.code[1107]?).bind decodeInstruction = some (.base (.ADD .x11 .x26 .x7)) := by rw [root_getElem?_eq 1107 (by unfold codeLen; omega)]; rfl
theorem dec_1108 : (image.code[1108]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1108 (by unfold codeLen; omega)]; rfl
theorem dec_1109 : (image.code[1109]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1109 (by unfold codeLen; omega)]; rfl
theorem dec_1110 : (image.code[1110]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1110 (by unfold codeLen; omega)]; rfl
theorem dec_1111 : (image.code[1111]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (40 : BitVec 12))) := by rw [root_getElem?_eq 1111 (by unfold codeLen; omega)]; rfl
theorem dec_1112 : (image.code[1112]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1112 (by unfold codeLen; omega)]; rfl
theorem dec_1113 : (image.code[1113]?).bind decodeInstruction = some (.base (.JAL .x1 (2095792 : BitVec 21))) := by rw [root_getElem?_eq 1113 (by unfold codeLen; omega)]; rfl
theorem dec_1114 : (image.code[1114]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1114 (by unfold codeLen; omega)]; rfl
theorem dec_1115 : (image.code[1115]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1115 (by unfold codeLen; omega)]; rfl
theorem dec_1116 : (image.code[1116]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1116 (by unfold codeLen; omega)]; rfl
theorem dec_1117 : (image.code[1117]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1117 (by unfold codeLen; omega)]; rfl
theorem dec_1118 : (image.code[1118]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1118 (by unfold codeLen; omega)]; rfl
theorem dec_1119 : (image.code[1119]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1119 (by unfold codeLen; omega)]; rfl
theorem dec_1120 : (image.code[1120]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1120 (by unfold codeLen; omega)]; rfl
theorem dec_1121 : (image.code[1121]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1121 (by unfold codeLen; omega)]; rfl
theorem dec_1122 : (image.code[1122]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1122 (by unfold codeLen; omega)]; rfl
theorem dec_1123 : (image.code[1123]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1123 (by unfold codeLen; omega)]; rfl
theorem dec_1124 : (image.code[1124]?).bind decodeInstruction = some (.base (.JAL .x1 (2093732 : BitVec 21))) := by rw [root_getElem?_eq 1124 (by unfold codeLen; omega)]; rfl
theorem dec_1125 : (image.code[1125]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 1125 (by unfold codeLen; omega)]; rfl
theorem dec_1126 : (image.code[1126]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1126 (by unfold codeLen; omega)]; rfl
theorem dec_1127 : (image.code[1127]?).bind decodeInstruction = some (.base (.ADD .x10 .x25 .x5)) := by rw [root_getElem?_eq 1127 (by unfold codeLen; omega)]; rfl
theorem dec_1128 : (image.code[1128]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1128 (by unfold codeLen; omega)]; rfl
theorem dec_1129 : (image.code[1129]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1129 (by unfold codeLen; omega)]; rfl
theorem dec_1130 : (image.code[1130]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1130 (by unfold codeLen; omega)]; rfl
theorem dec_1131 : (image.code[1131]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1131 (by unfold codeLen; omega)]; rfl
theorem dec_1132 : (image.code[1132]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1132 (by unfold codeLen; omega)]; rfl
theorem dec_1133 : (image.code[1133]?).bind decodeInstruction = some (.base (.JAL .x1 (2093224 : BitVec 21))) := by rw [root_getElem?_eq 1133 (by unfold codeLen; omega)]; rfl
theorem dec_1134 : (image.code[1134]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 1134 (by unfold codeLen; omega)]; rfl
theorem dec_1135 : (image.code[1135]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1135 (by unfold codeLen; omega)]; rfl
theorem dec_1136 : (image.code[1136]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 1136 (by unfold codeLen; omega)]; rfl
theorem dec_1137 : (image.code[1137]?).bind decodeInstruction = some (.base (.JAL .x0 (2096996 : BitVec 21))) := by rw [root_getElem?_eq 1137 (by unfold codeLen; omega)]; rfl
theorem dec_1138 : (image.code[1138]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 1138 (by unfold codeLen; omega)]; rfl
theorem dec_1139 : (image.code[1139]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1139 (by unfold codeLen; omega)]; rfl
theorem dec_1140 : (image.code[1140]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (72 : BitVec 12))) := by rw [root_getElem?_eq 1140 (by unfold codeLen; omega)]; rfl
theorem dec_1141 : (image.code[1141]?).bind decodeInstruction = some (.base (.JAL .x0 (2096632 : BitVec 21))) := by rw [root_getElem?_eq 1141 (by unfold codeLen; omega)]; rfl
theorem dec_1142 : (image.code[1142]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1142 (by unfold codeLen; omega)]; rfl
theorem dec_1143 : (image.code[1143]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 1143 (by unfold codeLen; omega)]; rfl
theorem dec_1144 : (image.code[1144]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 1144 (by unfold codeLen; omega)]; rfl
theorem dec_1145 : (image.code[1145]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (68 : BitVec 13))) := by rw [root_getElem?_eq 1145 (by unfold codeLen; omega)]; rfl
theorem dec_1146 : (image.code[1146]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1146 (by unfold codeLen; omega)]; rfl
theorem dec_1147 : (image.code[1147]?).bind decodeInstruction = some (.base (.MUL .x7 .x7 .x27)) := by rw [root_getElem?_eq 1147 (by unfold codeLen; omega)]; rfl
theorem dec_1148 : (image.code[1148]?).bind decodeInstruction = some (.base (.ADD .x7 .x19 .x7)) := by rw [root_getElem?_eq 1148 (by unfold codeLen; omega)]; rfl
theorem dec_1149 : (image.code[1149]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (72 : BitVec 12))) := by rw [root_getElem?_eq 1149 (by unfold codeLen; omega)]; rfl
theorem dec_1150 : (image.code[1150]?).bind decodeInstruction = some (.base (.MUL .x28 .x5 .x28)) := by rw [root_getElem?_eq 1150 (by unfold codeLen; omega)]; rfl
theorem dec_1151 : (image.code[1151]?).bind decodeInstruction = some (.base (.ADD .x10 .x7 .x28)) := by rw [root_getElem?_eq 1151 (by unfold codeLen; omega)]; rfl
theorem dec_1152 : (image.code[1152]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (240 : BitVec 12))) := by rw [root_getElem?_eq 1152 (by unfold codeLen; omega)]; rfl
theorem dec_1153 : (image.code[1153]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x6)) := by rw [root_getElem?_eq 1153 (by unfold codeLen; omega)]; rfl
theorem dec_1154 : (image.code[1154]?).bind decodeInstruction = some (.base (.ADD .x11 .x20 .x6)) := by rw [root_getElem?_eq 1154 (by unfold codeLen; omega)]; rfl
theorem dec_1155 : (image.code[1155]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (30 : BitVec 12))) := by rw [root_getElem?_eq 1155 (by unfold codeLen; omega)]; rfl
theorem dec_1156 : (image.code[1156]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 1156 (by unfold codeLen; omega)]; rfl
theorem dec_1157 : (image.code[1157]?).bind decodeInstruction = some (.base (.JAL .x1 (2095616 : BitVec 21))) := by rw [root_getElem?_eq 1157 (by unfold codeLen; omega)]; rfl
theorem dec_1158 : (image.code[1158]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 1158 (by unfold codeLen; omega)]; rfl
theorem dec_1159 : (image.code[1159]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1159 (by unfold codeLen; omega)]; rfl
theorem dec_1160 : (image.code[1160]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 1160 (by unfold codeLen; omega)]; rfl
theorem dec_1161 : (image.code[1161]?).bind decodeInstruction = some (.base (.JAL .x0 (2097084 : BitVec 21))) := by rw [root_getElem?_eq 1161 (by unfold codeLen; omega)]; rfl
theorem dec_1162 : (image.code[1162]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1162 (by unfold codeLen; omega)]; rfl
theorem dec_1163 : (image.code[1163]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (88 : BitVec 12))) := by rw [root_getElem?_eq 1163 (by unfold codeLen; omega)]; rfl
theorem dec_1164 : (image.code[1164]?).bind decodeInstruction = some (.base (.JAL .x1 (2095896 : BitVec 21))) := by rw [root_getElem?_eq 1164 (by unfold codeLen; omega)]; rfl
theorem dec_1165 : (image.code[1165]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1165 (by unfold codeLen; omega)]; rfl
theorem dec_1166 : (image.code[1166]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1166 (by unfold codeLen; omega)]; rfl
theorem dec_1167 : (image.code[1167]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1167 (by unfold codeLen; omega)]; rfl
theorem dec_1168 : (image.code[1168]?).bind decodeInstruction = some (.base (.ADD .x11 .x25 .x5)) := by rw [root_getElem?_eq 1168 (by unfold codeLen; omega)]; rfl
theorem dec_1169 : (image.code[1169]?).bind decodeInstruction = some (.base (.ADDI .x12 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 1169 (by unfold codeLen; omega)]; rfl
theorem dec_1170 : (image.code[1170]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1170 (by unfold codeLen; omega)]; rfl
theorem dec_1171 : (image.code[1171]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1171 (by unfold codeLen; omega)]; rfl
theorem dec_1172 : (image.code[1172]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1172 (by unfold codeLen; omega)]; rfl
theorem dec_1173 : (image.code[1173]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1173 (by unfold codeLen; omega)]; rfl
theorem dec_1174 : (image.code[1174]?).bind decodeInstruction = some (.base (.JAL .x1 (2093532 : BitVec 21))) := by rw [root_getElem?_eq 1174 (by unfold codeLen; omega)]; rfl
theorem dec_1175 : (image.code[1175]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1175 (by unfold codeLen; omega)]; rfl
theorem dec_1176 : (image.code[1176]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1176 (by unfold codeLen; omega)]; rfl
theorem dec_1177 : (image.code[1177]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1177 (by unfold codeLen; omega)]; rfl
theorem dec_1178 : (image.code[1178]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1178 (by unfold codeLen; omega)]; rfl
theorem dec_1179 : (image.code[1179]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1179 (by unfold codeLen; omega)]; rfl
theorem dec_1180 : (image.code[1180]?).bind decodeInstruction = some (.base (.ADD .x6 .x22 .x6)) := by rw [root_getElem?_eq 1180 (by unfold codeLen; omega)]; rfl
theorem dec_1181 : (image.code[1181]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (312 : BitVec 12))) := by rw [root_getElem?_eq 1181 (by unfold codeLen; omega)]; rfl
theorem dec_1182 : (image.code[1182]?).bind decodeInstruction = some (.base (.ADD .x11 .x6 .x7)) := by rw [root_getElem?_eq 1182 (by unfold codeLen; omega)]; rfl
theorem dec_1183 : (image.code[1183]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1183 (by unfold codeLen; omega)]; rfl
theorem dec_1184 : (image.code[1184]?).bind decodeInstruction = some (.base (.JAL .x1 (2092812 : BitVec 21))) := by rw [root_getElem?_eq 1184 (by unfold codeLen; omega)]; rfl
theorem dec_1185 : (image.code[1185]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1185 (by unfold codeLen; omega)]; rfl
theorem dec_1186 : (image.code[1186]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1186 (by unfold codeLen; omega)]; rfl
theorem dec_1187 : (image.code[1187]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1187 (by unfold codeLen; omega)]; rfl
theorem dec_1188 : (image.code[1188]?).bind decodeInstruction = some (.base (.ADD .x12 .x23 .x5)) := by rw [root_getElem?_eq 1188 (by unfold codeLen; omega)]; rfl
theorem dec_1189 : (image.code[1189]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1189 (by unfold codeLen; omega)]; rfl
theorem dec_1190 : (image.code[1190]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1190 (by unfold codeLen; omega)]; rfl
theorem dec_1191 : (image.code[1191]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1191 (by unfold codeLen; omega)]; rfl
theorem dec_1192 : (image.code[1192]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1192 (by unfold codeLen; omega)]; rfl
theorem dec_1193 : (image.code[1193]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1193 (by unfold codeLen; omega)]; rfl
theorem dec_1194 : (image.code[1194]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1194 (by unfold codeLen; omega)]; rfl
theorem dec_1195 : (image.code[1195]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1195 (by unfold codeLen; omega)]; rfl
theorem dec_1196 : (image.code[1196]?).bind decodeInstruction = some (.base (.JAL .x1 (2093444 : BitVec 21))) := by rw [root_getElem?_eq 1196 (by unfold codeLen; omega)]; rfl
theorem dec_1197 : (image.code[1197]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1197 (by unfold codeLen; omega)]; rfl
theorem dec_1198 : (image.code[1198]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1198 (by unfold codeLen; omega)]; rfl
theorem dec_1199 : (image.code[1199]?).bind decodeInstruction = some (.base (.ADD .x11 .x24 .x5)) := by rw [root_getElem?_eq 1199 (by unfold codeLen; omega)]; rfl
theorem dec_1200 : (image.code[1200]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1200 (by unfold codeLen; omega)]; rfl
theorem dec_1201 : (image.code[1201]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1201 (by unfold codeLen; omega)]; rfl
theorem dec_1202 : (image.code[1202]?).bind decodeInstruction = some (.base (.ADD .x6 .x22 .x6)) := by rw [root_getElem?_eq 1202 (by unfold codeLen; omega)]; rfl
theorem dec_1203 : (image.code[1203]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (312 : BitVec 12))) := by rw [root_getElem?_eq 1203 (by unfold codeLen; omega)]; rfl
theorem dec_1204 : (image.code[1204]?).bind decodeInstruction = some (.base (.ADD .x12 .x6 .x7)) := by rw [root_getElem?_eq 1204 (by unfold codeLen; omega)]; rfl
theorem dec_1205 : (image.code[1205]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1205 (by unfold codeLen; omega)]; rfl
theorem dec_1206 : (image.code[1206]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1206 (by unfold codeLen; omega)]; rfl
theorem dec_1207 : (image.code[1207]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1207 (by unfold codeLen; omega)]; rfl
theorem dec_1208 : (image.code[1208]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1208 (by unfold codeLen; omega)]; rfl
theorem dec_1209 : (image.code[1209]?).bind decodeInstruction = some (.base (.JAL .x1 (2092848 : BitVec 21))) := by rw [root_getElem?_eq 1209 (by unfold codeLen; omega)]; rfl
theorem dec_1210 : (image.code[1210]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1210 (by unfold codeLen; omega)]; rfl
theorem dec_1211 : (image.code[1211]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1211 (by unfold codeLen; omega)]; rfl
theorem dec_1212 : (image.code[1212]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1212 (by unfold codeLen; omega)]; rfl
theorem dec_1213 : (image.code[1213]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (2047 : BitVec 12))) := by rw [root_getElem?_eq 1213 (by unfold codeLen; omega)]; rfl
theorem dec_1214 : (image.code[1214]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1214 (by unfold codeLen; omega)]; rfl
theorem dec_1215 : (image.code[1215]?).bind decodeInstruction = some (.base (.JAL .x1 (2092728 : BitVec 21))) := by rw [root_getElem?_eq 1215 (by unfold codeLen; omega)]; rfl
theorem dec_1216 : (image.code[1216]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1216 (by unfold codeLen; omega)]; rfl
theorem dec_1217 : (image.code[1217]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1217 (by unfold codeLen; omega)]; rfl
theorem dec_1218 : (image.code[1218]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1218 (by unfold codeLen; omega)]; rfl
theorem dec_1219 : (image.code[1219]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1219 (by unfold codeLen; omega)]; rfl
theorem dec_1220 : (image.code[1220]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1220 (by unfold codeLen; omega)]; rfl
theorem dec_1221 : (image.code[1221]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1221 (by unfold codeLen; omega)]; rfl
theorem dec_1222 : (image.code[1222]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1222 (by unfold codeLen; omega)]; rfl
theorem dec_1223 : (image.code[1223]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1223 (by unfold codeLen; omega)]; rfl
theorem dec_1224 : (image.code[1224]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1224 (by unfold codeLen; omega)]; rfl
theorem dec_1225 : (image.code[1225]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1225 (by unfold codeLen; omega)]; rfl
theorem dec_1226 : (image.code[1226]?).bind decodeInstruction = some (.base (.JAL .x1 (2093324 : BitVec 21))) := by rw [root_getElem?_eq 1226 (by unfold codeLen; omega)]; rfl
theorem dec_1227 : (image.code[1227]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1227 (by unfold codeLen; omega)]; rfl
theorem dec_1228 : (image.code[1228]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1228 (by unfold codeLen; omega)]; rfl
theorem dec_1229 : (image.code[1229]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1229 (by unfold codeLen; omega)]; rfl
theorem dec_1230 : (image.code[1230]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (2046 : BitVec 12))) := by rw [root_getElem?_eq 1230 (by unfold codeLen; omega)]; rfl
theorem dec_1231 : (image.code[1231]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1231 (by unfold codeLen; omega)]; rfl
theorem dec_1232 : (image.code[1232]?).bind decodeInstruction = some (.base (.JAL .x1 (2092660 : BitVec 21))) := by rw [root_getElem?_eq 1232 (by unfold codeLen; omega)]; rfl
theorem dec_1233 : (image.code[1233]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1233 (by unfold codeLen; omega)]; rfl
theorem dec_1234 : (image.code[1234]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1234 (by unfold codeLen; omega)]; rfl
theorem dec_1235 : (image.code[1235]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1235 (by unfold codeLen; omega)]; rfl
theorem dec_1236 : (image.code[1236]?).bind decodeInstruction = some (.base (.ADD .x11 .x23 .x5)) := by rw [root_getElem?_eq 1236 (by unfold codeLen; omega)]; rfl
theorem dec_1237 : (image.code[1237]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (18 : BitVec 12))) := by rw [root_getElem?_eq 1237 (by unfold codeLen; omega)]; rfl
theorem dec_1238 : (image.code[1238]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1238 (by unfold codeLen; omega)]; rfl
theorem dec_1239 : (image.code[1239]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1239 (by unfold codeLen; omega)]; rfl
theorem dec_1240 : (image.code[1240]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1240 (by unfold codeLen; omega)]; rfl
theorem dec_1241 : (image.code[1241]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1241 (by unfold codeLen; omega)]; rfl
theorem dec_1242 : (image.code[1242]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1242 (by unfold codeLen; omega)]; rfl
theorem dec_1243 : (image.code[1243]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1243 (by unfold codeLen; omega)]; rfl
theorem dec_1244 : (image.code[1244]?).bind decodeInstruction = some (.base (.JAL .x1 (2093252 : BitVec 21))) := by rw [root_getElem?_eq 1244 (by unfold codeLen; omega)]; rfl
theorem dec_1245 : (image.code[1245]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1245 (by unfold codeLen; omega)]; rfl
theorem dec_1246 : (image.code[1246]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1246 (by unfold codeLen; omega)]; rfl
theorem dec_1247 : (image.code[1247]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1247 (by unfold codeLen; omega)]; rfl
theorem dec_1248 : (image.code[1248]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (18 : BitVec 12))) := by rw [root_getElem?_eq 1248 (by unfold codeLen; omega)]; rfl
theorem dec_1249 : (image.code[1249]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1249 (by unfold codeLen; omega)]; rfl
theorem dec_1250 : (image.code[1250]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1250 (by unfold codeLen; omega)]; rfl
theorem dec_1251 : (image.code[1251]?).bind decodeInstruction = some (.base (.SLLI .x12 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 1251 (by unfold codeLen; omega)]; rfl
theorem dec_1252 : (image.code[1252]?).bind decodeInstruction = some (.base (.JAL .x1 (2092868 : BitVec 21))) := by rw [root_getElem?_eq 1252 (by unfold codeLen; omega)]; rfl
theorem dec_1253 : (image.code[1253]?).bind decodeInstruction = some (.base (.BGE .x10 .x0 (140 : BitVec 13))) := by rw [root_getElem?_eq 1253 (by unfold codeLen; omega)]; rfl
theorem dec_1254 : (image.code[1254]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1254 (by unfold codeLen; omega)]; rfl
theorem dec_1255 : (image.code[1255]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x27)) := by rw [root_getElem?_eq 1255 (by unfold codeLen; omega)]; rfl
theorem dec_1256 : (image.code[1256]?).bind decodeInstruction = some (.base (.ADD .x6 .x19 .x6)) := by rw [root_getElem?_eq 1256 (by unfold codeLen; omega)]; rfl
theorem dec_1257 : (image.code[1257]?).bind decodeInstruction = some (.base (.SUB .x7 .x6 .x27)) := by rw [root_getElem?_eq 1257 (by unfold codeLen; omega)]; rfl
theorem dec_1258 : (image.code[1258]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1258 (by unfold codeLen; omega)]; rfl
theorem dec_1259 : (image.code[1259]?).bind decodeInstruction = some (.base (.BGE .x28 .x27 (36 : BitVec 13))) := by rw [root_getElem?_eq 1259 (by unfold codeLen; omega)]; rfl
theorem dec_1260 : (image.code[1260]?).bind decodeInstruction = some (.base (.ADD .x29 .x6 .x28)) := by rw [root_getElem?_eq 1260 (by unfold codeLen; omega)]; rfl
theorem dec_1261 : (image.code[1261]?).bind decodeInstruction = some (.base (.LD .x30 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 1261 (by unfold codeLen; omega)]; rfl
theorem dec_1262 : (image.code[1262]?).bind decodeInstruction = some (.base (.ADD .x31 .x7 .x28)) := by rw [root_getElem?_eq 1262 (by unfold codeLen; omega)]; rfl
theorem dec_1263 : (image.code[1263]?).bind decodeInstruction = some (.base (.LD .x10 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 1263 (by unfold codeLen; omega)]; rfl
theorem dec_1264 : (image.code[1264]?).bind decodeInstruction = some (.base (.SD .x29 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1264 (by unfold codeLen; omega)]; rfl
theorem dec_1265 : (image.code[1265]?).bind decodeInstruction = some (.base (.SD .x31 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 1265 (by unfold codeLen; omega)]; rfl
theorem dec_1266 : (image.code[1266]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (8 : BitVec 12))) := by rw [root_getElem?_eq 1266 (by unfold codeLen; omega)]; rfl
theorem dec_1267 : (image.code[1267]?).bind decodeInstruction = some (.base (.JAL .x0 (2097120 : BitVec 21))) := by rw [root_getElem?_eq 1267 (by unfold codeLen; omega)]; rfl
theorem dec_1268 : (image.code[1268]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1268 (by unfold codeLen; omega)]; rfl
theorem dec_1269 : (image.code[1269]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1269 (by unfold codeLen; omega)]; rfl
theorem dec_1270 : (image.code[1270]?).bind decodeInstruction = some (.base (.BEQ .x5 .x6 (16 : BitVec 13))) := by rw [root_getElem?_eq 1270 (by unfold codeLen; omega)]; rfl
theorem dec_1271 : (image.code[1271]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1271 (by unfold codeLen; omega)]; rfl
theorem dec_1272 : (image.code[1272]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1272 (by unfold codeLen; omega)]; rfl
theorem dec_1273 : (image.code[1273]?).bind decodeInstruction = some (.base (.JAL .x0 (2095992 : BitVec 21))) := by rw [root_getElem?_eq 1273 (by unfold codeLen; omega)]; rfl
theorem dec_1274 : (image.code[1274]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1274 (by unfold codeLen; omega)]; rfl
theorem dec_1275 : (image.code[1275]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1275 (by unfold codeLen; omega)]; rfl
theorem dec_1276 : (image.code[1276]?).bind decodeInstruction = some (.base (.JAL .x1 (2095216 : BitVec 21))) := by rw [root_getElem?_eq 1276 (by unfold codeLen; omega)]; rfl
theorem dec_1277 : (image.code[1277]?).bind decodeInstruction = some (.base (.ADDI .x10 .x23 (0 : BitVec 12))) := by rw [root_getElem?_eq 1277 (by unfold codeLen; omega)]; rfl
theorem dec_1278 : (image.code[1278]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (39 : BitVec 12))) := by rw [root_getElem?_eq 1278 (by unfold codeLen; omega)]; rfl
theorem dec_1279 : (image.code[1279]?).bind decodeInstruction = some (.base (.JAL .x1 (2092400 : BitVec 21))) := by rw [root_getElem?_eq 1279 (by unfold codeLen; omega)]; rfl
theorem dec_1280 : (image.code[1280]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (312 : BitVec 12))) := by rw [root_getElem?_eq 1280 (by unfold codeLen; omega)]; rfl
theorem dec_1281 : (image.code[1281]?).bind decodeInstruction = some (.base (.ADD .x10 .x23 .x5)) := by rw [root_getElem?_eq 1281 (by unfold codeLen; omega)]; rfl
theorem dec_1282 : (image.code[1282]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1282 (by unfold codeLen; omega)]; rfl
theorem dec_1283 : (image.code[1283]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1283 (by unfold codeLen; omega)]; rfl
theorem dec_1284 : (image.code[1284]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1284 (by unfold codeLen; omega)]; rfl
theorem dec_1285 : (image.code[1285]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (44 : BitVec 12))) := by rw [root_getElem?_eq 1285 (by unfold codeLen; omega)]; rfl
theorem dec_1286 : (image.code[1286]?).bind decodeInstruction = some (.base (.JAL .x1 (2092404 : BitVec 21))) := by rw [root_getElem?_eq 1286 (by unfold codeLen; omega)]; rfl
theorem dec_1287 : (image.code[1287]?).bind decodeInstruction = some (.base (.JAL .x0 (2095936 : BitVec 21))) := by rw [root_getElem?_eq 1287 (by unfold codeLen; omega)]; rfl
theorem dec_1288 : (image.code[1288]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1288 (by unfold codeLen; omega)]; rfl
theorem dec_1289 : (image.code[1289]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 1289 (by unfold codeLen; omega)]; rfl
theorem dec_1290 : (image.code[1290]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 1290 (by unfold codeLen; omega)]; rfl
theorem dec_1291 : (image.code[1291]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1291 (by unfold codeLen; omega)]; rfl
theorem dec_1292 : (image.code[1292]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (68 : BitVec 13))) := by rw [root_getElem?_eq 1292 (by unfold codeLen; omega)]; rfl
theorem dec_1293 : (image.code[1293]?).bind decodeInstruction = some (.base (.ADDI .x7 .x6 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1293 (by unfold codeLen; omega)]; rfl
theorem dec_1294 : (image.code[1294]?).bind decodeInstruction = some (.base (.MUL .x7 .x6 .x7)) := by rw [root_getElem?_eq 1294 (by unfold codeLen; omega)]; rfl
theorem dec_1295 : (image.code[1295]?).bind decodeInstruction = some (.base (.SRLI .x7 .x7 (1 : BitVec 6))) := by rw [root_getElem?_eq 1295 (by unfold codeLen; omega)]; rfl
theorem dec_1296 : (image.code[1296]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x5)) := by rw [root_getElem?_eq 1296 (by unfold codeLen; omega)]; rfl
theorem dec_1297 : (image.code[1297]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (320 : BitVec 12))) := by rw [root_getElem?_eq 1297 (by unfold codeLen; omega)]; rfl
theorem dec_1298 : (image.code[1298]?).bind decodeInstruction = some (.base (.MUL .x7 .x7 .x10)) := by rw [root_getElem?_eq 1298 (by unfold codeLen; omega)]; rfl
theorem dec_1299 : (image.code[1299]?).bind decodeInstruction = some (.base (.ADD .x10 .x26 .x7)) := by rw [root_getElem?_eq 1299 (by unfold codeLen; omega)]; rfl
theorem dec_1300 : (image.code[1300]?).bind decodeInstruction = some (.base (.MUL .x28 .x5 .x18)) := by rw [root_getElem?_eq 1300 (by unfold codeLen; omega)]; rfl
theorem dec_1301 : (image.code[1301]?).bind decodeInstruction = some (.base (.ADD .x11 .x25 .x28)) := by rw [root_getElem?_eq 1301 (by unfold codeLen; omega)]; rfl
theorem dec_1302 : (image.code[1302]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (83 : BitVec 12))) := by rw [root_getElem?_eq 1302 (by unfold codeLen; omega)]; rfl
theorem dec_1303 : (image.code[1303]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (40 : BitVec 12))) := by rw [root_getElem?_eq 1303 (by unfold codeLen; omega)]; rfl
theorem dec_1304 : (image.code[1304]?).bind decodeInstruction = some (.base (.JAL .x1 (2095028 : BitVec 21))) := by rw [root_getElem?_eq 1304 (by unfold codeLen; omega)]; rfl
theorem dec_1305 : (image.code[1305]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 1305 (by unfold codeLen; omega)]; rfl
theorem dec_1306 : (image.code[1306]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1306 (by unfold codeLen; omega)]; rfl
theorem dec_1307 : (image.code[1307]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 1307 (by unfold codeLen; omega)]; rfl
theorem dec_1308 : (image.code[1308]?).bind decodeInstruction = some (.base (.JAL .x0 (2097080 : BitVec 21))) := by rw [root_getElem?_eq 1308 (by unfold codeLen; omega)]; rfl
theorem dec_1309 : (image.code[1309]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1309 (by unfold codeLen; omega)]; rfl
theorem dec_1310 : (image.code[1310]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1310 (by unfold codeLen; omega)]; rfl
theorem dec_1311 : (image.code[1311]?).bind decodeInstruction = some (.base (.ADD .x10 .x23 .x5)) := by rw [root_getElem?_eq 1311 (by unfold codeLen; omega)]; rfl
theorem dec_1312 : (image.code[1312]?).bind decodeInstruction = some (.base (.ADD .x11 .x24 .x5)) := by rw [root_getElem?_eq 1312 (by unfold codeLen; omega)]; rfl
theorem dec_1313 : (image.code[1313]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1313 (by unfold codeLen; omega)]; rfl
theorem dec_1314 : (image.code[1314]?).bind decodeInstruction = some (.base (.JAL .x1 (2092292 : BitVec 21))) := by rw [root_getElem?_eq 1314 (by unfold codeLen; omega)]; rfl
theorem dec_1315 : (image.code[1315]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1315 (by unfold codeLen; omega)]; rfl
theorem dec_1316 : (image.code[1316]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1316 (by unfold codeLen; omega)]; rfl
theorem dec_1317 : (image.code[1317]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1317 (by unfold codeLen; omega)]; rfl
theorem dec_1318 : (image.code[1318]?).bind decodeInstruction = some (.base (.JAL .x0 (2095812 : BitVec 21))) := by rw [root_getElem?_eq 1318 (by unfold codeLen; omega)]; rfl
theorem dec_1319 : (image.code[1319]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (0 : BitVec 12))) := by rw [root_getElem?_eq 1319 (by unfold codeLen; omega)]; rfl
theorem dec_1320 : (image.code[1320]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 1320 (by unfold codeLen; omega)]; rfl
theorem dec_1321 : (image.code[1321]?).bind decodeInstruction = some (.base (.ADDI .x5 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1321 (by unfold codeLen; omega)]; rfl
theorem dec_1322 : (image.code[1322]?).bind decodeInstruction = some (.base (.MUL .x5 .x8 .x5)) := by rw [root_getElem?_eq 1322 (by unfold codeLen; omega)]; rfl
theorem dec_1323 : (image.code[1323]?).bind decodeInstruction = some (.base (.SRLI .x5 .x5 (1 : BitVec 6))) := by rw [root_getElem?_eq 1323 (by unfold codeLen; omega)]; rfl
theorem dec_1324 : (image.code[1324]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (320 : BitVec 12))) := by rw [root_getElem?_eq 1324 (by unfold codeLen; omega)]; rfl
theorem dec_1325 : (image.code[1325]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x6)) := by rw [root_getElem?_eq 1325 (by unfold codeLen; omega)]; rfl
theorem dec_1326 : (image.code[1326]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x5)) := by rw [root_getElem?_eq 1326 (by unfold codeLen; omega)]; rfl
theorem dec_1327 : (image.code[1327]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (240 : BitVec 12))) := by rw [root_getElem?_eq 1327 (by unfold codeLen; omega)]; rfl
theorem dec_1328 : (image.code[1328]?).bind decodeInstruction = some (.base (.SD .x5 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 1328 (by unfold codeLen; omega)]; rfl
theorem dec_1329 : (image.code[1329]?).bind decodeInstruction = some (.base (.SD .x5 .x10 (8 : BitVec 12))) := by rw [root_getElem?_eq 1329 (by unfold codeLen; omega)]; rfl
theorem dec_1330 : (image.code[1330]?).bind decodeInstruction = some (.base (.SD .x5 .x11 (16 : BitVec 12))) := by rw [root_getElem?_eq 1330 (by unfold codeLen; omega)]; rfl
theorem dec_1331 : (image.code[1331]?).bind decodeInstruction = some (.base (.SUB .x6 .x11 .x10)) := by rw [root_getElem?_eq 1331 (by unfold codeLen; omega)]; rfl
theorem dec_1332 : (image.code[1332]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (48 : BitVec 12))) := by rw [root_getElem?_eq 1332 (by unfold codeLen; omega)]; rfl
theorem dec_1333 : (image.code[1333]?).bind decodeInstruction = some (.base (.SD .x5 .x0 (40 : BitVec 12))) := by rw [root_getElem?_eq 1333 (by unfold codeLen; omega)]; rfl
theorem dec_1334 : (image.code[1334]?).bind decodeInstruction = some (.base (.ADDI .x7 .x5 (128 : BitVec 12))) := by rw [root_getElem?_eq 1334 (by unfold codeLen; omega)]; rfl
theorem dec_1335 : (image.code[1335]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (64 : BitVec 12))) := by rw [root_getElem?_eq 1335 (by unfold codeLen; omega)]; rfl
theorem dec_1336 : (image.code[1336]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (152 : BitVec 12))) := by rw [root_getElem?_eq 1336 (by unfold codeLen; omega)]; rfl
theorem dec_1337 : (image.code[1337]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x28)) := by rw [root_getElem?_eq 1337 (by unfold codeLen; omega)]; rfl
theorem dec_1338 : (image.code[1338]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (72 : BitVec 12))) := by rw [root_getElem?_eq 1338 (by unfold codeLen; omega)]; rfl
theorem dec_1339 : (image.code[1339]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x28)) := by rw [root_getElem?_eq 1339 (by unfold codeLen; omega)]; rfl
theorem dec_1340 : (image.code[1340]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (80 : BitVec 12))) := by rw [root_getElem?_eq 1340 (by unfold codeLen; omega)]; rfl
theorem dec_1341 : (image.code[1341]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x28)) := by rw [root_getElem?_eq 1341 (by unfold codeLen; omega)]; rfl
theorem dec_1342 : (image.code[1342]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (88 : BitVec 12))) := by rw [root_getElem?_eq 1342 (by unfold codeLen; omega)]; rfl
theorem dec_1343 : (image.code[1343]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x28)) := by rw [root_getElem?_eq 1343 (by unfold codeLen; omega)]; rfl
theorem dec_1344 : (image.code[1344]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (96 : BitVec 12))) := by rw [root_getElem?_eq 1344 (by unfold codeLen; omega)]; rfl
theorem dec_1345 : (image.code[1345]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (20 : BitVec 12))) := by rw [root_getElem?_eq 1345 (by unfold codeLen; omega)]; rfl
theorem dec_1346 : (image.code[1346]?).bind decodeInstruction = some (.base (.MUL .x29 .x29 .x18)) := by rw [root_getElem?_eq 1346 (by unfold codeLen; omega)]; rfl
theorem dec_1347 : (image.code[1347]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 1347 (by unfold codeLen; omega)]; rfl
theorem dec_1348 : (image.code[1348]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (104 : BitVec 12))) := by rw [root_getElem?_eq 1348 (by unfold codeLen; omega)]; rfl
theorem dec_1349 : (image.code[1349]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x18)) := by rw [root_getElem?_eq 1349 (by unfold codeLen; omega)]; rfl
theorem dec_1350 : (image.code[1350]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (112 : BitVec 12))) := by rw [root_getElem?_eq 1350 (by unfold codeLen; omega)]; rfl
theorem dec_1351 : (image.code[1351]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x18)) := by rw [root_getElem?_eq 1351 (by unfold codeLen; omega)]; rfl
theorem dec_1352 : (image.code[1352]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (120 : BitVec 12))) := by rw [root_getElem?_eq 1352 (by unfold codeLen; omega)]; rfl
theorem dec_1353 : (image.code[1353]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (72 : BitVec 12))) := by rw [root_getElem?_eq 1353 (by unfold codeLen; omega)]; rfl
theorem dec_1354 : (image.code[1354]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1354 (by unfold codeLen; omega)]; rfl
theorem dec_1355 : (image.code[1355]?).bind decodeInstruction = some (.base (.SD .x7 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 1355 (by unfold codeLen; omega)]; rfl
theorem dec_1356 : (image.code[1356]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1356 (by unfold codeLen; omega)]; rfl
theorem dec_1357 : (image.code[1357]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1357 (by unfold codeLen; omega)]; rfl
theorem dec_1358 : (image.code[1358]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 1358 (by unfold codeLen; omega)]; rfl
theorem dec_1359 : (image.code[1359]?).bind decodeInstruction = some (.base (.BGE .x29 .x6 (28 : BitVec 13))) := by rw [root_getElem?_eq 1359 (by unfold codeLen; omega)]; rfl
theorem dec_1360 : (image.code[1360]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (72 : BitVec 12))) := by rw [root_getElem?_eq 1360 (by unfold codeLen; omega)]; rfl
theorem dec_1361 : (image.code[1361]?).bind decodeInstruction = some (.base (.SLLI .x28 .x29 (3 : BitVec 6))) := by rw [root_getElem?_eq 1361 (by unfold codeLen; omega)]; rfl
theorem dec_1362 : (image.code[1362]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x28)) := by rw [root_getElem?_eq 1362 (by unfold codeLen; omega)]; rfl
theorem dec_1363 : (image.code[1363]?).bind decodeInstruction = some (.base (.SD .x7 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1363 (by unfold codeLen; omega)]; rfl
theorem dec_1364 : (image.code[1364]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (1 : BitVec 12))) := by rw [root_getElem?_eq 1364 (by unfold codeLen; omega)]; rfl
theorem dec_1365 : (image.code[1365]?).bind decodeInstruction = some (.base (.JAL .x0 (2097120 : BitVec 21))) := by rw [root_getElem?_eq 1365 (by unfold codeLen; omega)]; rfl
theorem dec_1366 : (image.code[1366]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1366 (by unfold codeLen; omega)]; rfl
theorem dec_1367 : (image.code[1367]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (8 : BitVec 12))) := by rw [root_getElem?_eq 1367 (by unfold codeLen; omega)]; rfl
theorem dec_1368 : (image.code[1368]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1368 (by unfold codeLen; omega)]; rfl
theorem dec_1369 : (image.code[1369]?).bind decodeInstruction = some (.base (.ADD .x11 .x23 .x6)) := by rw [root_getElem?_eq 1369 (by unfold codeLen; omega)]; rfl
theorem dec_1370 : (image.code[1370]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1370 (by unfold codeLen; omega)]; rfl
theorem dec_1371 : (image.code[1371]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1371 (by unfold codeLen; omega)]; rfl
theorem dec_1372 : (image.code[1372]?).bind decodeInstruction = some (.base (.SLLI .x13 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 1372 (by unfold codeLen; omega)]; rfl
theorem dec_1373 : (image.code[1373]?).bind decodeInstruction = some (.base (.JAL .x1 (2094752 : BitVec 21))) := by rw [root_getElem?_eq 1373 (by unfold codeLen; omega)]; rfl
theorem dec_1374 : (image.code[1374]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1374 (by unfold codeLen; omega)]; rfl
theorem dec_1375 : (image.code[1375]?).bind decodeInstruction = some (.base (.ADDI .x11 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1375 (by unfold codeLen; omega)]; rfl
theorem dec_1376 : (image.code[1376]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (1001 : BitVec 12))) := by rw [root_getElem?_eq 1376 (by unfold codeLen; omega)]; rfl
theorem dec_1377 : (image.code[1377]?).bind decodeInstruction = some (.base (.SLLI .x13 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 1377 (by unfold codeLen; omega)]; rfl
theorem dec_1378 : (image.code[1378]?).bind decodeInstruction = some (.base (.JAL .x1 (2094668 : BitVec 21))) := by rw [root_getElem?_eq 1378 (by unfold codeLen; omega)]; rfl
theorem dec_1379 : (image.code[1379]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1379 (by unfold codeLen; omega)]; rfl
theorem dec_1380 : (image.code[1380]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1380 (by unfold codeLen; omega)]; rfl
theorem dec_1381 : (image.code[1381]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1381 (by unfold codeLen; omega)]; rfl
theorem dec_1382 : (image.code[1382]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (1000 : BitVec 12))) := by rw [root_getElem?_eq 1382 (by unfold codeLen; omega)]; rfl
theorem dec_1383 : (image.code[1383]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1383 (by unfold codeLen; omega)]; rfl
theorem dec_1384 : (image.code[1384]?).bind decodeInstruction = some (.base (.JAL .x1 (2092052 : BitVec 21))) := by rw [root_getElem?_eq 1384 (by unfold codeLen; omega)]; rfl
theorem dec_1385 : (image.code[1385]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1385 (by unfold codeLen; omega)]; rfl
theorem dec_1386 : (image.code[1386]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1386 (by unfold codeLen; omega)]; rfl
theorem dec_1387 : (image.code[1387]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1387 (by unfold codeLen; omega)]; rfl
theorem dec_1388 : (image.code[1388]?).bind decodeInstruction = some (.base (.ADDI .x11 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1388 (by unfold codeLen; omega)]; rfl
theorem dec_1389 : (image.code[1389]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1389 (by unfold codeLen; omega)]; rfl
theorem dec_1390 : (image.code[1390]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1390 (by unfold codeLen; omega)]; rfl
theorem dec_1391 : (image.code[1391]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1391 (by unfold codeLen; omega)]; rfl
theorem dec_1392 : (image.code[1392]?).bind decodeInstruction = some (.base (.JAL .x1 (2091588 : BitVec 21))) := by rw [root_getElem?_eq 1392 (by unfold codeLen; omega)]; rfl
theorem dec_1393 : (image.code[1393]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1393 (by unfold codeLen; omega)]; rfl
theorem dec_1394 : (image.code[1394]?).bind decodeInstruction = some (.base (.LD .x10 .x10 (112 : BitVec 12))) := by rw [root_getElem?_eq 1394 (by unfold codeLen; omega)]; rfl
theorem dec_1395 : (image.code[1395]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1395 (by unfold codeLen; omega)]; rfl
theorem dec_1396 : (image.code[1396]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1396 (by unfold codeLen; omega)]; rfl
theorem dec_1397 : (image.code[1397]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1397 (by unfold codeLen; omega)]; rfl
theorem dec_1398 : (image.code[1398]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (20 : BitVec 12))) := by rw [root_getElem?_eq 1398 (by unfold codeLen; omega)]; rfl
theorem dec_1399 : (image.code[1399]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1399 (by unfold codeLen; omega)]; rfl
theorem dec_1400 : (image.code[1400]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1400 (by unfold codeLen; omega)]; rfl
theorem dec_1401 : (image.code[1401]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1401 (by unfold codeLen; omega)]; rfl
theorem dec_1402 : (image.code[1402]?).bind decodeInstruction = some (.base (.JAL .x1 (2092076 : BitVec 21))) := by rw [root_getElem?_eq 1402 (by unfold codeLen; omega)]; rfl
theorem dec_1403 : (image.code[1403]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1403 (by unfold codeLen; omega)]; rfl
theorem dec_1404 : (image.code[1404]?).bind decodeInstruction = some (.base (.LD .x10 .x10 (104 : BitVec 12))) := by rw [root_getElem?_eq 1404 (by unfold codeLen; omega)]; rfl
theorem dec_1405 : (image.code[1405]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1405 (by unfold codeLen; omega)]; rfl
theorem dec_1406 : (image.code[1406]?).bind decodeInstruction = some (.base (.LD .x11 .x11 (112 : BitVec 12))) := by rw [root_getElem?_eq 1406 (by unfold codeLen; omega)]; rfl
theorem dec_1407 : (image.code[1407]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1407 (by unfold codeLen; omega)]; rfl
theorem dec_1408 : (image.code[1408]?).bind decodeInstruction = some (.base (.JAL .x1 (2091916 : BitVec 21))) := by rw [root_getElem?_eq 1408 (by unfold codeLen; omega)]; rfl
theorem dec_1409 : (image.code[1409]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1409 (by unfold codeLen; omega)]; rfl
theorem dec_1410 : (image.code[1410]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 1410 (by unfold codeLen; omega)]; rfl
theorem dec_1411 : (image.code[1411]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1411 (by unfold codeLen; omega)]; rfl
theorem dec_1412 : (image.code[1412]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (96 : BitVec 12))) := by rw [root_getElem?_eq 1412 (by unfold codeLen; omega)]; rfl
theorem dec_1413 : (image.code[1413]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)) := by rw [root_getElem?_eq 1413 (by unfold codeLen; omega)]; rfl
theorem dec_1414 : (image.code[1414]?).bind decodeInstruction = some (.base (.LD .x11 .x5 (112 : BitVec 12))) := by rw [root_getElem?_eq 1414 (by unfold codeLen; omega)]; rfl
theorem dec_1415 : (image.code[1415]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1415 (by unfold codeLen; omega)]; rfl
theorem dec_1416 : (image.code[1416]?).bind decodeInstruction = some (.base (.JAL .x1 (2091884 : BitVec 21))) := by rw [root_getElem?_eq 1416 (by unfold codeLen; omega)]; rfl
theorem dec_1417 : (image.code[1417]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1417 (by unfold codeLen; omega)]; rfl
theorem dec_1418 : (image.code[1418]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 1418 (by unfold codeLen; omega)]; rfl
theorem dec_1419 : (image.code[1419]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1419 (by unfold codeLen; omega)]; rfl
theorem dec_1420 : (image.code[1420]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (24 : BitVec 12))) := by rw [root_getElem?_eq 1420 (by unfold codeLen; omega)]; rfl
theorem dec_1421 : (image.code[1421]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (88 : BitVec 12))) := by rw [root_getElem?_eq 1421 (by unfold codeLen; omega)]; rfl
theorem dec_1422 : (image.code[1422]?).bind decodeInstruction = some (.base (.SLLI .x28 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 1422 (by unfold codeLen; omega)]; rfl
theorem dec_1423 : (image.code[1423]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x28)) := by rw [root_getElem?_eq 1423 (by unfold codeLen; omega)]; rfl
theorem dec_1424 : (image.code[1424]?).bind decodeInstruction = some (.base (.SD .x7 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1424 (by unfold codeLen; omega)]; rfl
theorem dec_1425 : (image.code[1425]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1425 (by unfold codeLen; omega)]; rfl
theorem dec_1426 : (image.code[1426]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1426 (by unfold codeLen; omega)]; rfl
theorem dec_1427 : (image.code[1427]?).bind decodeInstruction = some (.base (.MUL .x7 .x6 .x18)) := by rw [root_getElem?_eq 1427 (by unfold codeLen; omega)]; rfl
theorem dec_1428 : (image.code[1428]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (120 : BitVec 12))) := by rw [root_getElem?_eq 1428 (by unfold codeLen; omega)]; rfl
theorem dec_1429 : (image.code[1429]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by rw [root_getElem?_eq 1429 (by unfold codeLen; omega)]; rfl
theorem dec_1430 : (image.code[1430]?).bind decodeInstruction = some (.base (.ADDI .x11 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1430 (by unfold codeLen; omega)]; rfl
theorem dec_1431 : (image.code[1431]?).bind decodeInstruction = some (.base (.JAL .x1 (2091792 : BitVec 21))) := by rw [root_getElem?_eq 1431 (by unfold codeLen; omega)]; rfl
theorem dec_1432 : (image.code[1432]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1432 (by unfold codeLen; omega)]; rfl
theorem dec_1433 : (image.code[1433]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1433 (by unfold codeLen; omega)]; rfl
theorem dec_1434 : (image.code[1434]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (1 : BitVec 12))) := by rw [root_getElem?_eq 1434 (by unfold codeLen; omega)]; rfl
theorem dec_1435 : (image.code[1435]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (32 : BitVec 12))) := by rw [root_getElem?_eq 1435 (by unfold codeLen; omega)]; rfl
theorem dec_1436 : (image.code[1436]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1436 (by unfold codeLen; omega)]; rfl
theorem dec_1437 : (image.code[1437]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (32 : BitVec 12))) := by rw [root_getElem?_eq 1437 (by unfold codeLen; omega)]; rfl
theorem dec_1438 : (image.code[1438]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 1438 (by unfold codeLen; omega)]; rfl
theorem dec_1439 : (image.code[1439]?).bind decodeInstruction = some (.base (.BGE .x6 .x7 (304 : BitVec 13))) := by rw [root_getElem?_eq 1439 (by unfold codeLen; omega)]; rfl
theorem dec_1440 : (image.code[1440]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1440 (by unfold codeLen; omega)]; rfl
theorem dec_1441 : (image.code[1441]?).bind decodeInstruction = some (.base (.SLLI .x29 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 1441 (by unfold codeLen; omega)]; rfl
theorem dec_1442 : (image.code[1442]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x29)) := by rw [root_getElem?_eq 1442 (by unfold codeLen; omega)]; rfl
theorem dec_1443 : (image.code[1443]?).bind decodeInstruction = some (.base (.LD .x30 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 1443 (by unfold codeLen; omega)]; rfl
theorem dec_1444 : (image.code[1444]?).bind decodeInstruction = some (.base (.BEQ .x30 .x0 (264 : BitVec 13))) := by rw [root_getElem?_eq 1444 (by unfold codeLen; omega)]; rfl
theorem dec_1445 : (image.code[1445]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (8 : BitVec 12))) := by rw [root_getElem?_eq 1445 (by unfold codeLen; omega)]; rfl
theorem dec_1446 : (image.code[1446]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1446 (by unfold codeLen; omega)]; rfl
theorem dec_1447 : (image.code[1447]?).bind decodeInstruction = some (.base (.ADD .x29 .x7 .x6)) := by rw [root_getElem?_eq 1447 (by unfold codeLen; omega)]; rfl
theorem dec_1448 : (image.code[1448]?).bind decodeInstruction = some (.base (.ADD .x28 .x7 .x28)) := by rw [root_getElem?_eq 1448 (by unfold codeLen; omega)]; rfl
theorem dec_1449 : (image.code[1449]?).bind decodeInstruction = some (.base (.ADDI .x31 .x29 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1449 (by unfold codeLen; omega)]; rfl
theorem dec_1450 : (image.code[1450]?).bind decodeInstruction = some (.base (.MUL .x31 .x29 .x31)) := by rw [root_getElem?_eq 1450 (by unfold codeLen; omega)]; rfl
theorem dec_1451 : (image.code[1451]?).bind decodeInstruction = some (.base (.SRLI .x31 .x31 (1 : BitVec 6))) := by rw [root_getElem?_eq 1451 (by unfold codeLen; omega)]; rfl
theorem dec_1452 : (image.code[1452]?).bind decodeInstruction = some (.base (.ADD .x31 .x31 .x28)) := by rw [root_getElem?_eq 1452 (by unfold codeLen; omega)]; rfl
theorem dec_1453 : (image.code[1453]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (320 : BitVec 12))) := by rw [root_getElem?_eq 1453 (by unfold codeLen; omega)]; rfl
theorem dec_1454 : (image.code[1454]?).bind decodeInstruction = some (.base (.MUL .x31 .x31 .x11)) := by rw [root_getElem?_eq 1454 (by unfold codeLen; omega)]; rfl
theorem dec_1455 : (image.code[1455]?).bind decodeInstruction = some (.base (.ADD .x11 .x26 .x31)) := by rw [root_getElem?_eq 1455 (by unfold codeLen; omega)]; rfl
theorem dec_1456 : (image.code[1456]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1456 (by unfold codeLen; omega)]; rfl
theorem dec_1457 : (image.code[1457]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1457 (by unfold codeLen; omega)]; rfl
theorem dec_1458 : (image.code[1458]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1458 (by unfold codeLen; omega)]; rfl
theorem dec_1459 : (image.code[1459]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (40 : BitVec 12))) := by rw [root_getElem?_eq 1459 (by unfold codeLen; omega)]; rfl
theorem dec_1460 : (image.code[1460]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1460 (by unfold codeLen; omega)]; rfl
theorem dec_1461 : (image.code[1461]?).bind decodeInstruction = some (.base (.JAL .x1 (2094400 : BitVec 21))) := by rw [root_getElem?_eq 1461 (by unfold codeLen; omega)]; rfl
theorem dec_1462 : (image.code[1462]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1462 (by unfold codeLen; omega)]; rfl
theorem dec_1463 : (image.code[1463]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (32 : BitVec 12))) := by rw [root_getElem?_eq 1463 (by unfold codeLen; omega)]; rfl
theorem dec_1464 : (image.code[1464]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1464 (by unfold codeLen; omega)]; rfl
theorem dec_1465 : (image.code[1465]?).bind decodeInstruction = some (.base (.SLLI .x29 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 1465 (by unfold codeLen; omega)]; rfl
theorem dec_1466 : (image.code[1466]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x29)) := by rw [root_getElem?_eq 1466 (by unfold codeLen; omega)]; rfl
theorem dec_1467 : (image.code[1467]?).bind decodeInstruction = some (.base (.LD .x30 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 1467 (by unfold codeLen; omega)]; rfl
theorem dec_1468 : (image.code[1468]?).bind decodeInstruction = some (.base (.BLT .x30 .x0 (88 : BitVec 13))) := by rw [root_getElem?_eq 1468 (by unfold codeLen; omega)]; rfl
theorem dec_1469 : (image.code[1469]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1469 (by unfold codeLen; omega)]; rfl
theorem dec_1470 : (image.code[1470]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1470 (by unfold codeLen; omega)]; rfl
theorem dec_1471 : (image.code[1471]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1471 (by unfold codeLen; omega)]; rfl
theorem dec_1472 : (image.code[1472]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1472 (by unfold codeLen; omega)]; rfl
theorem dec_1473 : (image.code[1473]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1473 (by unfold codeLen; omega)]; rfl
theorem dec_1474 : (image.code[1474]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1474 (by unfold codeLen; omega)]; rfl
theorem dec_1475 : (image.code[1475]?).bind decodeInstruction = some (.base (.ADDI .x12 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 1475 (by unfold codeLen; omega)]; rfl
theorem dec_1476 : (image.code[1476]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1476 (by unfold codeLen; omega)]; rfl
theorem dec_1477 : (image.code[1477]?).bind decodeInstruction = some (.base (.JAL .x1 (2094272 : BitVec 21))) := by rw [root_getElem?_eq 1477 (by unfold codeLen; omega)]; rfl
theorem dec_1478 : (image.code[1478]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1478 (by unfold codeLen; omega)]; rfl
theorem dec_1479 : (image.code[1479]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1479 (by unfold codeLen; omega)]; rfl
theorem dec_1480 : (image.code[1480]?).bind decodeInstruction = some (.base (.MUL .x7 .x6 .x18)) := by rw [root_getElem?_eq 1480 (by unfold codeLen; omega)]; rfl
theorem dec_1481 : (image.code[1481]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (120 : BitVec 12))) := by rw [root_getElem?_eq 1481 (by unfold codeLen; omega)]; rfl
theorem dec_1482 : (image.code[1482]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by rw [root_getElem?_eq 1482 (by unfold codeLen; omega)]; rfl
theorem dec_1483 : (image.code[1483]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1483 (by unfold codeLen; omega)]; rfl
theorem dec_1484 : (image.code[1484]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1484 (by unfold codeLen; omega)]; rfl
theorem dec_1485 : (image.code[1485]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1485 (by unfold codeLen; omega)]; rfl
theorem dec_1486 : (image.code[1486]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1486 (by unfold codeLen; omega)]; rfl
theorem dec_1487 : (image.code[1487]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1487 (by unfold codeLen; omega)]; rfl
theorem dec_1488 : (image.code[1488]?).bind decodeInstruction = some (.base (.JAL .x1 (2091732 : BitVec 21))) := by rw [root_getElem?_eq 1488 (by unfold codeLen; omega)]; rfl
theorem dec_1489 : (image.code[1489]?).bind decodeInstruction = some (.base (.JAL .x0 (84 : BitVec 21))) := by rw [root_getElem?_eq 1489 (by unfold codeLen; omega)]; rfl
theorem dec_1490 : (image.code[1490]?).bind decodeInstruction = some (.base (.SUB .x12 .x0 .x30)) := by rw [root_getElem?_eq 1490 (by unfold codeLen; omega)]; rfl
theorem dec_1491 : (image.code[1491]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1491 (by unfold codeLen; omega)]; rfl
theorem dec_1492 : (image.code[1492]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1492 (by unfold codeLen; omega)]; rfl
theorem dec_1493 : (image.code[1493]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1493 (by unfold codeLen; omega)]; rfl
theorem dec_1494 : (image.code[1494]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1494 (by unfold codeLen; omega)]; rfl
theorem dec_1495 : (image.code[1495]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1495 (by unfold codeLen; omega)]; rfl
theorem dec_1496 : (image.code[1496]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1496 (by unfold codeLen; omega)]; rfl
theorem dec_1497 : (image.code[1497]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1497 (by unfold codeLen; omega)]; rfl
theorem dec_1498 : (image.code[1498]?).bind decodeInstruction = some (.base (.JAL .x1 (2094188 : BitVec 21))) := by rw [root_getElem?_eq 1498 (by unfold codeLen; omega)]; rfl
theorem dec_1499 : (image.code[1499]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1499 (by unfold codeLen; omega)]; rfl

end HermiteSVP.Gen

end _mod_Submission_Fetch2
