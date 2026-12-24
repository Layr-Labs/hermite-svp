import Submission.Code

/-! Decoded RV64IM instruction lemmas [1500..1999]. -/
namespace HermiteSVP.Gen
open Riscv RiscvZkvm.Rv64

theorem dec_1500 : (image.code[1500]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1500 (by unfold codeLen; omega)]; rfl
theorem dec_1501 : (image.code[1501]?).bind decodeInstruction = some (.base (.MUL .x7 .x6 .x18)) := by rw [root_getElem?_eq 1501 (by unfold codeLen; omega)]; rfl
theorem dec_1502 : (image.code[1502]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (120 : BitVec 12))) := by rw [root_getElem?_eq 1502 (by unfold codeLen; omega)]; rfl
theorem dec_1503 : (image.code[1503]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by rw [root_getElem?_eq 1503 (by unfold codeLen; omega)]; rfl
theorem dec_1504 : (image.code[1504]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1504 (by unfold codeLen; omega)]; rfl
theorem dec_1505 : (image.code[1505]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1505 (by unfold codeLen; omega)]; rfl
theorem dec_1506 : (image.code[1506]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1506 (by unfold codeLen; omega)]; rfl
theorem dec_1507 : (image.code[1507]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1507 (by unfold codeLen; omega)]; rfl
theorem dec_1508 : (image.code[1508]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1508 (by unfold codeLen; omega)]; rfl
theorem dec_1509 : (image.code[1509]?).bind decodeInstruction = some (.base (.JAL .x1 (2091720 : BitVec 21))) := by rw [root_getElem?_eq 1509 (by unfold codeLen; omega)]; rfl
theorem dec_1510 : (image.code[1510]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1510 (by unfold codeLen; omega)]; rfl
theorem dec_1511 : (image.code[1511]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (32 : BitVec 12))) := by rw [root_getElem?_eq 1511 (by unfold codeLen; omega)]; rfl
theorem dec_1512 : (image.code[1512]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (1 : BitVec 12))) := by rw [root_getElem?_eq 1512 (by unfold codeLen; omega)]; rfl
theorem dec_1513 : (image.code[1513]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (32 : BitVec 12))) := by rw [root_getElem?_eq 1513 (by unfold codeLen; omega)]; rfl
theorem dec_1514 : (image.code[1514]?).bind decodeInstruction = some (.base (.JAL .x0 (2096840 : BitVec 21))) := by rw [root_getElem?_eq 1514 (by unfold codeLen; omega)]; rfl
theorem dec_1515 : (image.code[1515]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1515 (by unfold codeLen; omega)]; rfl
theorem dec_1516 : (image.code[1516]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 1516 (by unfold codeLen; omega)]; rfl
theorem dec_1517 : (image.code[1517]?).bind decodeInstruction = some (.base (.JAL .x1 (2091448 : BitVec 21))) := by rw [root_getElem?_eq 1517 (by unfold codeLen; omega)]; rfl
theorem dec_1518 : (image.code[1518]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1518 (by unfold codeLen; omega)]; rfl
theorem dec_1519 : (image.code[1519]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1519 (by unfold codeLen; omega)]; rfl
theorem dec_1520 : (image.code[1520]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (1 : BitVec 12))) := by rw [root_getElem?_eq 1520 (by unfold codeLen; omega)]; rfl
theorem dec_1521 : (image.code[1521]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1521 (by unfold codeLen; omega)]; rfl
theorem dec_1522 : (image.code[1522]?).bind decodeInstruction = some (.base (.LD .x11 .x5 (96 : BitVec 12))) := by rw [root_getElem?_eq 1522 (by unfold codeLen; omega)]; rfl
theorem dec_1523 : (image.code[1523]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x6)) := by rw [root_getElem?_eq 1523 (by unfold codeLen; omega)]; rfl
theorem dec_1524 : (image.code[1524]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1524 (by unfold codeLen; omega)]; rfl
theorem dec_1525 : (image.code[1525]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (16 : BitVec 12))) := by rw [root_getElem?_eq 1525 (by unfold codeLen; omega)]; rfl
theorem dec_1526 : (image.code[1526]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1526 (by unfold codeLen; omega)]; rfl
theorem dec_1527 : (image.code[1527]?).bind decodeInstruction = some (.base (.SLLI .x13 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 1527 (by unfold codeLen; omega)]; rfl
theorem dec_1528 : (image.code[1528]?).bind decodeInstruction = some (.base (.ADDI .x13 .x13 (4094 : BitVec 12))) := by rw [root_getElem?_eq 1528 (by unfold codeLen; omega)]; rfl
theorem dec_1529 : (image.code[1529]?).bind decodeInstruction = some (.base (.JAL .x1 (2094128 : BitVec 21))) := by rw [root_getElem?_eq 1529 (by unfold codeLen; omega)]; rfl
theorem dec_1530 : (image.code[1530]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1530 (by unfold codeLen; omega)]; rfl
theorem dec_1531 : (image.code[1531]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (8 : BitVec 12))) := by rw [root_getElem?_eq 1531 (by unfold codeLen; omega)]; rfl
theorem dec_1532 : (image.code[1532]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1532 (by unfold codeLen; omega)]; rfl
theorem dec_1533 : (image.code[1533]?).bind decodeInstruction = some (.base (.ADD .x6 .x6 .x7)) := by rw [root_getElem?_eq 1533 (by unfold codeLen; omega)]; rfl
theorem dec_1534 : (image.code[1534]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1534 (by unfold codeLen; omega)]; rfl
theorem dec_1535 : (image.code[1535]?).bind decodeInstruction = some (.base (.ADD .x12 .x23 .x6)) := by rw [root_getElem?_eq 1535 (by unfold codeLen; omega)]; rfl
theorem dec_1536 : (image.code[1536]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1536 (by unfold codeLen; omega)]; rfl
theorem dec_1537 : (image.code[1537]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1537 (by unfold codeLen; omega)]; rfl
theorem dec_1538 : (image.code[1538]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1538 (by unfold codeLen; omega)]; rfl
theorem dec_1539 : (image.code[1539]?).bind decodeInstruction = some (.base (.ADDI .x11 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1539 (by unfold codeLen; omega)]; rfl
theorem dec_1540 : (image.code[1540]?).bind decodeInstruction = some (.base (.JAL .x1 (2093036 : BitVec 21))) := by rw [root_getElem?_eq 1540 (by unfold codeLen; omega)]; rfl
theorem dec_1541 : (image.code[1541]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1541 (by unfold codeLen; omega)]; rfl
theorem dec_1542 : (image.code[1542]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1542 (by unfold codeLen; omega)]; rfl
theorem dec_1543 : (image.code[1543]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1543 (by unfold codeLen; omega)]; rfl
theorem dec_1544 : (image.code[1544]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1544 (by unfold codeLen; omega)]; rfl
theorem dec_1545 : (image.code[1545]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1545 (by unfold codeLen; omega)]; rfl
theorem dec_1546 : (image.code[1546]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1546 (by unfold codeLen; omega)]; rfl
theorem dec_1547 : (image.code[1547]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (20 : BitVec 12))) := by rw [root_getElem?_eq 1547 (by unfold codeLen; omega)]; rfl
theorem dec_1548 : (image.code[1548]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1548 (by unfold codeLen; omega)]; rfl
theorem dec_1549 : (image.code[1549]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1549 (by unfold codeLen; omega)]; rfl
theorem dec_1550 : (image.code[1550]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1550 (by unfold codeLen; omega)]; rfl
theorem dec_1551 : (image.code[1551]?).bind decodeInstruction = some (.base (.JAL .x1 (2091480 : BitVec 21))) := by rw [root_getElem?_eq 1551 (by unfold codeLen; omega)]; rfl
theorem dec_1552 : (image.code[1552]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (18 : BitVec 12))) := by rw [root_getElem?_eq 1552 (by unfold codeLen; omega)]; rfl
theorem dec_1553 : (image.code[1553]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1553 (by unfold codeLen; omega)]; rfl
theorem dec_1554 : (image.code[1554]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1554 (by unfold codeLen; omega)]; rfl
theorem dec_1555 : (image.code[1555]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1555 (by unfold codeLen; omega)]; rfl
theorem dec_1556 : (image.code[1556]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1556 (by unfold codeLen; omega)]; rfl
theorem dec_1557 : (image.code[1557]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1557 (by unfold codeLen; omega)]; rfl
theorem dec_1558 : (image.code[1558]?).bind decodeInstruction = some (.base (.ADDI .x9 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 1558 (by unfold codeLen; omega)]; rfl
theorem dec_1559 : (image.code[1559]?).bind decodeInstruction = some (.base (.ADDI .x18 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1559 (by unfold codeLen; omega)]; rfl
theorem dec_1560 : (image.code[1560]?).bind decodeInstruction = some (.base (.JAL .x1 (2093704 : BitVec 21))) := by rw [root_getElem?_eq 1560 (by unfold codeLen; omega)]; rfl
theorem dec_1561 : (image.code[1561]?).bind decodeInstruction = some (.base (.ADDI .x9 .x0 (94 : BitVec 12))) := by rw [root_getElem?_eq 1561 (by unfold codeLen; omega)]; rfl
theorem dec_1562 : (image.code[1562]?).bind decodeInstruction = some (.base (.ADDI .x18 .x0 (752 : BitVec 12))) := by rw [root_getElem?_eq 1562 (by unfold codeLen; omega)]; rfl
theorem dec_1563 : (image.code[1563]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (18 : BitVec 12))) := by rw [root_getElem?_eq 1563 (by unfold codeLen; omega)]; rfl
theorem dec_1564 : (image.code[1564]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1564 (by unfold codeLen; omega)]; rfl
theorem dec_1565 : (image.code[1565]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1565 (by unfold codeLen; omega)]; rfl
theorem dec_1566 : (image.code[1566]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (18 : BitVec 12))) := by rw [root_getElem?_eq 1566 (by unfold codeLen; omega)]; rfl
theorem dec_1567 : (image.code[1567]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1567 (by unfold codeLen; omega)]; rfl
theorem dec_1568 : (image.code[1568]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1568 (by unfold codeLen; omega)]; rfl
theorem dec_1569 : (image.code[1569]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (20 : BitVec 12))) := by rw [root_getElem?_eq 1569 (by unfold codeLen; omega)]; rfl
theorem dec_1570 : (image.code[1570]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1570 (by unfold codeLen; omega)]; rfl
theorem dec_1571 : (image.code[1571]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1571 (by unfold codeLen; omega)]; rfl
theorem dec_1572 : (image.code[1572]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 1572 (by unfold codeLen; omega)]; rfl
theorem dec_1573 : (image.code[1573]?).bind decodeInstruction = some (.base (.JAL .x1 (2091392 : BitVec 21))) := by rw [root_getElem?_eq 1573 (by unfold codeLen; omega)]; rfl
theorem dec_1574 : (image.code[1574]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1574 (by unfold codeLen; omega)]; rfl
theorem dec_1575 : (image.code[1575]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1575 (by unfold codeLen; omega)]; rfl
theorem dec_1576 : (image.code[1576]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1576 (by unfold codeLen; omega)]; rfl
theorem dec_1577 : (image.code[1577]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (18 : BitVec 12))) := by rw [root_getElem?_eq 1577 (by unfold codeLen; omega)]; rfl
theorem dec_1578 : (image.code[1578]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1578 (by unfold codeLen; omega)]; rfl
theorem dec_1579 : (image.code[1579]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1579 (by unfold codeLen; omega)]; rfl
theorem dec_1580 : (image.code[1580]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 1580 (by unfold codeLen; omega)]; rfl
theorem dec_1581 : (image.code[1581]?).bind decodeInstruction = some (.base (.JAL .x1 (2091224 : BitVec 21))) := by rw [root_getElem?_eq 1581 (by unfold codeLen; omega)]; rfl
theorem dec_1582 : (image.code[1582]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1582 (by unfold codeLen; omega)]; rfl
theorem dec_1583 : (image.code[1583]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1583 (by unfold codeLen; omega)]; rfl
theorem dec_1584 : (image.code[1584]?).bind decodeInstruction = some (.base (.ADD .x5 .x22 .x5)) := by rw [root_getElem?_eq 1584 (by unfold codeLen; omega)]; rfl
theorem dec_1585 : (image.code[1585]?).bind decodeInstruction = some (.base (.SD .x5 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1585 (by unfold codeLen; omega)]; rfl
theorem dec_1586 : (image.code[1586]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1586 (by unfold codeLen; omega)]; rfl
theorem dec_1587 : (image.code[1587]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1587 (by unfold codeLen; omega)]; rfl
theorem dec_1588 : (image.code[1588]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1588 (by unfold codeLen; omega)]; rfl
theorem dec_1589 : (image.code[1589]?).bind decodeInstruction = some (.base (.LD .x11 .x5 (120 : BitVec 12))) := by rw [root_getElem?_eq 1589 (by unfold codeLen; omega)]; rfl
theorem dec_1590 : (image.code[1590]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x6)) := by rw [root_getElem?_eq 1590 (by unfold codeLen; omega)]; rfl
theorem dec_1591 : (image.code[1591]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 1591 (by unfold codeLen; omega)]; rfl
theorem dec_1592 : (image.code[1592]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x7)) := by rw [root_getElem?_eq 1592 (by unfold codeLen; omega)]; rfl
theorem dec_1593 : (image.code[1593]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1593 (by unfold codeLen; omega)]; rfl
theorem dec_1594 : (image.code[1594]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1594 (by unfold codeLen; omega)]; rfl
theorem dec_1595 : (image.code[1595]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1595 (by unfold codeLen; omega)]; rfl
theorem dec_1596 : (image.code[1596]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (3 : BitVec 12))) := by rw [root_getElem?_eq 1596 (by unfold codeLen; omega)]; rfl
theorem dec_1597 : (image.code[1597]?).bind decodeInstruction = some (.base (.JAL .x1 (2091160 : BitVec 21))) := by rw [root_getElem?_eq 1597 (by unfold codeLen; omega)]; rfl
theorem dec_1598 : (image.code[1598]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1598 (by unfold codeLen; omega)]; rfl
theorem dec_1599 : (image.code[1599]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1599 (by unfold codeLen; omega)]; rfl
theorem dec_1600 : (image.code[1600]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1600 (by unfold codeLen; omega)]; rfl
theorem dec_1601 : (image.code[1601]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1601 (by unfold codeLen; omega)]; rfl
theorem dec_1602 : (image.code[1602]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1602 (by unfold codeLen; omega)]; rfl
theorem dec_1603 : (image.code[1603]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1603 (by unfold codeLen; omega)]; rfl
theorem dec_1604 : (image.code[1604]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (3 : BitVec 12))) := by rw [root_getElem?_eq 1604 (by unfold codeLen; omega)]; rfl
theorem dec_1605 : (image.code[1605]?).bind decodeInstruction = some (.base (.JAL .x1 (2091208 : BitVec 21))) := by rw [root_getElem?_eq 1605 (by unfold codeLen; omega)]; rfl
theorem dec_1606 : (image.code[1606]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1606 (by unfold codeLen; omega)]; rfl
theorem dec_1607 : (image.code[1607]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1607 (by unfold codeLen; omega)]; rfl
theorem dec_1608 : (image.code[1608]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1608 (by unfold codeLen; omega)]; rfl
theorem dec_1609 : (image.code[1609]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1609 (by unfold codeLen; omega)]; rfl
theorem dec_1610 : (image.code[1610]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1610 (by unfold codeLen; omega)]; rfl
theorem dec_1611 : (image.code[1611]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1611 (by unfold codeLen; omega)]; rfl
theorem dec_1612 : (image.code[1612]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1612 (by unfold codeLen; omega)]; rfl
theorem dec_1613 : (image.code[1613]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (3 : BitVec 12))) := by rw [root_getElem?_eq 1613 (by unfold codeLen; omega)]; rfl
theorem dec_1614 : (image.code[1614]?).bind decodeInstruction = some (.base (.JAL .x1 (2091228 : BitVec 21))) := by rw [root_getElem?_eq 1614 (by unfold codeLen; omega)]; rfl
theorem dec_1615 : (image.code[1615]?).bind decodeInstruction = some (.base (.ADDI .x5 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1615 (by unfold codeLen; omega)]; rfl
theorem dec_1616 : (image.code[1616]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (8 : BitVec 12))) := by rw [root_getElem?_eq 1616 (by unfold codeLen; omega)]; rfl
theorem dec_1617 : (image.code[1617]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1617 (by unfold codeLen; omega)]; rfl
theorem dec_1618 : (image.code[1618]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1618 (by unfold codeLen; omega)]; rfl
theorem dec_1619 : (image.code[1619]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 1619 (by unfold codeLen; omega)]; rfl
theorem dec_1620 : (image.code[1620]?).bind decodeInstruction = some (.base (.SLLI .x29 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 1620 (by unfold codeLen; omega)]; rfl
theorem dec_1621 : (image.code[1621]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 1621 (by unfold codeLen; omega)]; rfl
theorem dec_1622 : (image.code[1622]?).bind decodeInstruction = some (.base (.SD .x7 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 1622 (by unfold codeLen; omega)]; rfl
theorem dec_1623 : (image.code[1623]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1623 (by unfold codeLen; omega)]; rfl
theorem dec_1624 : (image.code[1624]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1624 (by unfold codeLen; omega)]; rfl
theorem dec_1625 : (image.code[1625]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1625 (by unfold codeLen; omega)]; rfl
theorem dec_1626 : (image.code[1626]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1626 (by unfold codeLen; omega)]; rfl
theorem dec_1627 : (image.code[1627]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1627 (by unfold codeLen; omega)]; rfl
theorem dec_1628 : (image.code[1628]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1628 (by unfold codeLen; omega)]; rfl
theorem dec_1629 : (image.code[1629]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1629 (by unfold codeLen; omega)]; rfl
theorem dec_1630 : (image.code[1630]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (3 : BitVec 12))) := by rw [root_getElem?_eq 1630 (by unfold codeLen; omega)]; rfl
theorem dec_1631 : (image.code[1631]?).bind decodeInstruction = some (.base (.JAL .x1 (2091232 : BitVec 21))) := by rw [root_getElem?_eq 1631 (by unfold codeLen; omega)]; rfl
theorem dec_1632 : (image.code[1632]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1632 (by unfold codeLen; omega)]; rfl
theorem dec_1633 : (image.code[1633]?).bind decodeInstruction = some (.base (.ADDI .x11 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1633 (by unfold codeLen; omega)]; rfl
theorem dec_1634 : (image.code[1634]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (20 : BitVec 12))) := by rw [root_getElem?_eq 1634 (by unfold codeLen; omega)]; rfl
theorem dec_1635 : (image.code[1635]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1635 (by unfold codeLen; omega)]; rfl
theorem dec_1636 : (image.code[1636]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1636 (by unfold codeLen; omega)]; rfl
theorem dec_1637 : (image.code[1637]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (3 : BitVec 12))) := by rw [root_getElem?_eq 1637 (by unfold codeLen; omega)]; rfl
theorem dec_1638 : (image.code[1638]?).bind decodeInstruction = some (.base (.JAL .x1 (2091204 : BitVec 21))) := by rw [root_getElem?_eq 1638 (by unfold codeLen; omega)]; rfl
theorem dec_1639 : (image.code[1639]?).bind decodeInstruction = some (.base (.ADDI .x5 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1639 (by unfold codeLen; omega)]; rfl
theorem dec_1640 : (image.code[1640]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (8 : BitVec 12))) := by rw [root_getElem?_eq 1640 (by unfold codeLen; omega)]; rfl
theorem dec_1641 : (image.code[1641]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1641 (by unfold codeLen; omega)]; rfl
theorem dec_1642 : (image.code[1642]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1642 (by unfold codeLen; omega)]; rfl
theorem dec_1643 : (image.code[1643]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1643 (by unfold codeLen; omega)]; rfl
theorem dec_1644 : (image.code[1644]?).bind decodeInstruction = some (.base (.SLLI .x29 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 1644 (by unfold codeLen; omega)]; rfl
theorem dec_1645 : (image.code[1645]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 1645 (by unfold codeLen; omega)]; rfl
theorem dec_1646 : (image.code[1646]?).bind decodeInstruction = some (.base (.SD .x7 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 1646 (by unfold codeLen; omega)]; rfl
theorem dec_1647 : (image.code[1647]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1647 (by unfold codeLen; omega)]; rfl
theorem dec_1648 : (image.code[1648]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1648 (by unfold codeLen; omega)]; rfl
theorem dec_1649 : (image.code[1649]?).bind decodeInstruction = some (.base (.SLLI .x29 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 1649 (by unfold codeLen; omega)]; rfl
theorem dec_1650 : (image.code[1650]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1650 (by unfold codeLen; omega)]; rfl
theorem dec_1651 : (image.code[1651]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 1651 (by unfold codeLen; omega)]; rfl
theorem dec_1652 : (image.code[1652]?).bind decodeInstruction = some (.base (.LD .x28 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 1652 (by unfold codeLen; omega)]; rfl
theorem dec_1653 : (image.code[1653]?).bind decodeInstruction = some (.base (.LD .x30 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 1653 (by unfold codeLen; omega)]; rfl
theorem dec_1654 : (image.code[1654]?).bind decodeInstruction = some (.base (.ADD .x30 .x30 .x29)) := by rw [root_getElem?_eq 1654 (by unfold codeLen; omega)]; rfl
theorem dec_1655 : (image.code[1655]?).bind decodeInstruction = some (.base (.LD .x30 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 1655 (by unfold codeLen; omega)]; rfl
theorem dec_1656 : (image.code[1656]?).bind decodeInstruction = some (.base (.BLT .x30 .x28 (624 : BitVec 13))) := by rw [root_getElem?_eq 1656 (by unfold codeLen; omega)]; rfl
theorem dec_1657 : (image.code[1657]?).bind decodeInstruction = some (.base (.MUL .x7 .x6 .x18)) := by rw [root_getElem?_eq 1657 (by unfold codeLen; omega)]; rfl
theorem dec_1658 : (image.code[1658]?).bind decodeInstruction = some (.base (.LD .x11 .x5 (120 : BitVec 12))) := by rw [root_getElem?_eq 1658 (by unfold codeLen; omega)]; rfl
theorem dec_1659 : (image.code[1659]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x7)) := by rw [root_getElem?_eq 1659 (by unfold codeLen; omega)]; rfl
theorem dec_1660 : (image.code[1660]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1660 (by unfold codeLen; omega)]; rfl
theorem dec_1661 : (image.code[1661]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1661 (by unfold codeLen; omega)]; rfl
theorem dec_1662 : (image.code[1662]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1662 (by unfold codeLen; omega)]; rfl
theorem dec_1663 : (image.code[1663]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1663 (by unfold codeLen; omega)]; rfl
theorem dec_1664 : (image.code[1664]?).bind decodeInstruction = some (.base (.JAL .x1 (2090892 : BitVec 21))) := by rw [root_getElem?_eq 1664 (by unfold codeLen; omega)]; rfl
theorem dec_1665 : (image.code[1665]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1665 (by unfold codeLen; omega)]; rfl
theorem dec_1666 : (image.code[1666]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1666 (by unfold codeLen; omega)]; rfl
theorem dec_1667 : (image.code[1667]?).bind decodeInstruction = some (.base (.SLLI .x29 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 1667 (by unfold codeLen; omega)]; rfl
theorem dec_1668 : (image.code[1668]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1668 (by unfold codeLen; omega)]; rfl
theorem dec_1669 : (image.code[1669]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 1669 (by unfold codeLen; omega)]; rfl
theorem dec_1670 : (image.code[1670]?).bind decodeInstruction = some (.base (.LD .x11 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 1670 (by unfold codeLen; omega)]; rfl
theorem dec_1671 : (image.code[1671]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1671 (by unfold codeLen; omega)]; rfl
theorem dec_1672 : (image.code[1672]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1672 (by unfold codeLen; omega)]; rfl
theorem dec_1673 : (image.code[1673]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1673 (by unfold codeLen; omega)]; rfl
theorem dec_1674 : (image.code[1674]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (30 : BitVec 12))) := by rw [root_getElem?_eq 1674 (by unfold codeLen; omega)]; rfl
theorem dec_1675 : (image.code[1675]?).bind decodeInstruction = some (.base (.JAL .x1 (2090888 : BitVec 21))) := by rw [root_getElem?_eq 1675 (by unfold codeLen; omega)]; rfl
theorem dec_1676 : (image.code[1676]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1676 (by unfold codeLen; omega)]; rfl
theorem dec_1677 : (image.code[1677]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1677 (by unfold codeLen; omega)]; rfl
theorem dec_1678 : (image.code[1678]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1678 (by unfold codeLen; omega)]; rfl
theorem dec_1679 : (image.code[1679]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (512 : BitVec 12))) := by rw [root_getElem?_eq 1679 (by unfold codeLen; omega)]; rfl
theorem dec_1680 : (image.code[1680]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by rw [root_getElem?_eq 1680 (by unfold codeLen; omega)]; rfl
theorem dec_1681 : (image.code[1681]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1681 (by unfold codeLen; omega)]; rfl
theorem dec_1682 : (image.code[1682]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1682 (by unfold codeLen; omega)]; rfl
theorem dec_1683 : (image.code[1683]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1683 (by unfold codeLen; omega)]; rfl
theorem dec_1684 : (image.code[1684]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1684 (by unfold codeLen; omega)]; rfl
theorem dec_1685 : (image.code[1685]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (30 : BitVec 12))) := by rw [root_getElem?_eq 1685 (by unfold codeLen; omega)]; rfl
theorem dec_1686 : (image.code[1686]?).bind decodeInstruction = some (.base (.JAL .x1 (2090940 : BitVec 21))) := by rw [root_getElem?_eq 1686 (by unfold codeLen; omega)]; rfl
theorem dec_1687 : (image.code[1687]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1687 (by unfold codeLen; omega)]; rfl
theorem dec_1688 : (image.code[1688]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1688 (by unfold codeLen; omega)]; rfl
theorem dec_1689 : (image.code[1689]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1689 (by unfold codeLen; omega)]; rfl
theorem dec_1690 : (image.code[1690]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1690 (by unfold codeLen; omega)]; rfl
theorem dec_1691 : (image.code[1691]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1691 (by unfold codeLen; omega)]; rfl
theorem dec_1692 : (image.code[1692]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1692 (by unfold codeLen; omega)]; rfl
theorem dec_1693 : (image.code[1693]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1693 (by unfold codeLen; omega)]; rfl
theorem dec_1694 : (image.code[1694]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1694 (by unfold codeLen; omega)]; rfl
theorem dec_1695 : (image.code[1695]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1695 (by unfold codeLen; omega)]; rfl
theorem dec_1696 : (image.code[1696]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1696 (by unfold codeLen; omega)]; rfl
theorem dec_1697 : (image.code[1697]?).bind decodeInstruction = some (.base (.JAL .x1 (2091440 : BitVec 21))) := by rw [root_getElem?_eq 1697 (by unfold codeLen; omega)]; rfl
theorem dec_1698 : (image.code[1698]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1698 (by unfold codeLen; omega)]; rfl
theorem dec_1699 : (image.code[1699]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1699 (by unfold codeLen; omega)]; rfl
theorem dec_1700 : (image.code[1700]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1700 (by unfold codeLen; omega)]; rfl
theorem dec_1701 : (image.code[1701]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1701 (by unfold codeLen; omega)]; rfl
theorem dec_1702 : (image.code[1702]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1702 (by unfold codeLen; omega)]; rfl
theorem dec_1703 : (image.code[1703]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1703 (by unfold codeLen; omega)]; rfl
theorem dec_1704 : (image.code[1704]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (512 : BitVec 12))) := by rw [root_getElem?_eq 1704 (by unfold codeLen; omega)]; rfl
theorem dec_1705 : (image.code[1705]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x7)) := by rw [root_getElem?_eq 1705 (by unfold codeLen; omega)]; rfl
theorem dec_1706 : (image.code[1706]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1706 (by unfold codeLen; omega)]; rfl
theorem dec_1707 : (image.code[1707]?).bind decodeInstruction = some (.base (.JAL .x1 (2090720 : BitVec 21))) := by rw [root_getElem?_eq 1707 (by unfold codeLen; omega)]; rfl
theorem dec_1708 : (image.code[1708]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1708 (by unfold codeLen; omega)]; rfl
theorem dec_1709 : (image.code[1709]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (8 : BitVec 12))) := by rw [root_getElem?_eq 1709 (by unfold codeLen; omega)]; rfl
theorem dec_1710 : (image.code[1710]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1710 (by unfold codeLen; omega)]; rfl
theorem dec_1711 : (image.code[1711]?).bind decodeInstruction = some (.base (.ADD .x6 .x6 .x7)) := by rw [root_getElem?_eq 1711 (by unfold codeLen; omega)]; rfl
theorem dec_1712 : (image.code[1712]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1712 (by unfold codeLen; omega)]; rfl
theorem dec_1713 : (image.code[1713]?).bind decodeInstruction = some (.base (.ADD .x12 .x23 .x6)) := by rw [root_getElem?_eq 1713 (by unfold codeLen; omega)]; rfl
theorem dec_1714 : (image.code[1714]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1714 (by unfold codeLen; omega)]; rfl
theorem dec_1715 : (image.code[1715]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1715 (by unfold codeLen; omega)]; rfl
theorem dec_1716 : (image.code[1716]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1716 (by unfold codeLen; omega)]; rfl
theorem dec_1717 : (image.code[1717]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1717 (by unfold codeLen; omega)]; rfl
theorem dec_1718 : (image.code[1718]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1718 (by unfold codeLen; omega)]; rfl
theorem dec_1719 : (image.code[1719]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1719 (by unfold codeLen; omega)]; rfl
theorem dec_1720 : (image.code[1720]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1720 (by unfold codeLen; omega)]; rfl
theorem dec_1721 : (image.code[1721]?).bind decodeInstruction = some (.base (.JAL .x1 (2091344 : BitVec 21))) := by rw [root_getElem?_eq 1721 (by unfold codeLen; omega)]; rfl
theorem dec_1722 : (image.code[1722]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1722 (by unfold codeLen; omega)]; rfl
theorem dec_1723 : (image.code[1723]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1723 (by unfold codeLen; omega)]; rfl
theorem dec_1724 : (image.code[1724]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1724 (by unfold codeLen; omega)]; rfl
theorem dec_1725 : (image.code[1725]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1725 (by unfold codeLen; omega)]; rfl
theorem dec_1726 : (image.code[1726]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1726 (by unfold codeLen; omega)]; rfl
theorem dec_1727 : (image.code[1727]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1727 (by unfold codeLen; omega)]; rfl
theorem dec_1728 : (image.code[1728]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (512 : BitVec 12))) := by rw [root_getElem?_eq 1728 (by unfold codeLen; omega)]; rfl
theorem dec_1729 : (image.code[1729]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x7)) := by rw [root_getElem?_eq 1729 (by unfold codeLen; omega)]; rfl
theorem dec_1730 : (image.code[1730]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1730 (by unfold codeLen; omega)]; rfl
theorem dec_1731 : (image.code[1731]?).bind decodeInstruction = some (.base (.JAL .x1 (2090624 : BitVec 21))) := by rw [root_getElem?_eq 1731 (by unfold codeLen; omega)]; rfl
theorem dec_1732 : (image.code[1732]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1732 (by unfold codeLen; omega)]; rfl
theorem dec_1733 : (image.code[1733]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1733 (by unfold codeLen; omega)]; rfl
theorem dec_1734 : (image.code[1734]?).bind decodeInstruction = some (.base (.MUL .x7 .x6 .x18)) := by rw [root_getElem?_eq 1734 (by unfold codeLen; omega)]; rfl
theorem dec_1735 : (image.code[1735]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (96 : BitVec 12))) := by rw [root_getElem?_eq 1735 (by unfold codeLen; omega)]; rfl
theorem dec_1736 : (image.code[1736]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by rw [root_getElem?_eq 1736 (by unfold codeLen; omega)]; rfl
theorem dec_1737 : (image.code[1737]?).bind decodeInstruction = some (.base (.ADD .x11 .x10 .x18)) := by rw [root_getElem?_eq 1737 (by unfold codeLen; omega)]; rfl
theorem dec_1738 : (image.code[1738]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1738 (by unfold codeLen; omega)]; rfl
theorem dec_1739 : (image.code[1739]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1739 (by unfold codeLen; omega)]; rfl
theorem dec_1740 : (image.code[1740]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1740 (by unfold codeLen; omega)]; rfl
theorem dec_1741 : (image.code[1741]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1741 (by unfold codeLen; omega)]; rfl
theorem dec_1742 : (image.code[1742]?).bind decodeInstruction = some (.base (.JAL .x1 (2090788 : BitVec 21))) := by rw [root_getElem?_eq 1742 (by unfold codeLen; omega)]; rfl
theorem dec_1743 : (image.code[1743]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1743 (by unfold codeLen; omega)]; rfl
theorem dec_1744 : (image.code[1744]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1744 (by unfold codeLen; omega)]; rfl
theorem dec_1745 : (image.code[1745]?).bind decodeInstruction = some (.base (.MUL .x7 .x6 .x18)) := by rw [root_getElem?_eq 1745 (by unfold codeLen; omega)]; rfl
theorem dec_1746 : (image.code[1746]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (96 : BitVec 12))) := by rw [root_getElem?_eq 1746 (by unfold codeLen; omega)]; rfl
theorem dec_1747 : (image.code[1747]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by rw [root_getElem?_eq 1747 (by unfold codeLen; omega)]; rfl
theorem dec_1748 : (image.code[1748]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (20 : BitVec 12))) := by rw [root_getElem?_eq 1748 (by unfold codeLen; omega)]; rfl
theorem dec_1749 : (image.code[1749]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1749 (by unfold codeLen; omega)]; rfl
theorem dec_1750 : (image.code[1750]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1750 (by unfold codeLen; omega)]; rfl
theorem dec_1751 : (image.code[1751]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1751 (by unfold codeLen; omega)]; rfl
theorem dec_1752 : (image.code[1752]?).bind decodeInstruction = some (.base (.JAL .x1 (2090868 : BitVec 21))) := by rw [root_getElem?_eq 1752 (by unfold codeLen; omega)]; rfl
theorem dec_1753 : (image.code[1753]?).bind decodeInstruction = some (.base (.BLT .x10 .x0 (200 : BitVec 13))) := by rw [root_getElem?_eq 1753 (by unfold codeLen; omega)]; rfl
theorem dec_1754 : (image.code[1754]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1754 (by unfold codeLen; omega)]; rfl
theorem dec_1755 : (image.code[1755]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1755 (by unfold codeLen; omega)]; rfl
theorem dec_1756 : (image.code[1756]?).bind decodeInstruction = some (.base (.SLLI .x29 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 1756 (by unfold codeLen; omega)]; rfl
theorem dec_1757 : (image.code[1757]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1757 (by unfold codeLen; omega)]; rfl
theorem dec_1758 : (image.code[1758]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 1758 (by unfold codeLen; omega)]; rfl
theorem dec_1759 : (image.code[1759]?).bind decodeInstruction = some (.base (.LD .x28 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 1759 (by unfold codeLen; omega)]; rfl
theorem dec_1760 : (image.code[1760]?).bind decodeInstruction = some (.base (.SLTU .x28 .x0 .x28)) := by rw [root_getElem?_eq 1760 (by unfold codeLen; omega)]; rfl
theorem dec_1761 : (image.code[1761]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (88 : BitVec 12))) := by rw [root_getElem?_eq 1761 (by unfold codeLen; omega)]; rfl
theorem dec_1762 : (image.code[1762]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 1762 (by unfold codeLen; omega)]; rfl
theorem dec_1763 : (image.code[1763]?).bind decodeInstruction = some (.base (.LD .x30 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 1763 (by unfold codeLen; omega)]; rfl
theorem dec_1764 : (image.code[1764]?).bind decodeInstruction = some (.base (.OR .x28 .x28 .x30)) := by rw [root_getElem?_eq 1764 (by unfold codeLen; omega)]; rfl
theorem dec_1765 : (image.code[1765]?).bind decodeInstruction = some (.base (.BEQ .x6 .x0 (32 : BitVec 13))) := by rw [root_getElem?_eq 1765 (by unfold codeLen; omega)]; rfl
theorem dec_1766 : (image.code[1766]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1766 (by unfold codeLen; omega)]; rfl
theorem dec_1767 : (image.code[1767]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (24 : BitVec 12))) := by rw [root_getElem?_eq 1767 (by unfold codeLen; omega)]; rfl
theorem dec_1768 : (image.code[1768]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (88 : BitVec 12))) := by rw [root_getElem?_eq 1768 (by unfold codeLen; omega)]; rfl
theorem dec_1769 : (image.code[1769]?).bind decodeInstruction = some (.base (.SLLI .x29 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 1769 (by unfold codeLen; omega)]; rfl
theorem dec_1770 : (image.code[1770]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 1770 (by unfold codeLen; omega)]; rfl
theorem dec_1771 : (image.code[1771]?).bind decodeInstruction = some (.base (.SD .x7 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 1771 (by unfold codeLen; omega)]; rfl
theorem dec_1772 : (image.code[1772]?).bind decodeInstruction = some (.base (.JAL .x0 (2095764 : BitVec 21))) := by rw [root_getElem?_eq 1772 (by unfold codeLen; omega)]; rfl
theorem dec_1773 : (image.code[1773]?).bind decodeInstruction = some (.base (.BEQ .x28 .x0 (120 : BitVec 13))) := by rw [root_getElem?_eq 1773 (by unfold codeLen; omega)]; rfl
theorem dec_1774 : (image.code[1774]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1774 (by unfold codeLen; omega)]; rfl
theorem dec_1775 : (image.code[1775]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1775 (by unfold codeLen; omega)]; rfl
theorem dec_1776 : (image.code[1776]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1776 (by unfold codeLen; omega)]; rfl
theorem dec_1777 : (image.code[1777]?).bind decodeInstruction = some (.base (.LD .x11 .x5 (112 : BitVec 12))) := by rw [root_getElem?_eq 1777 (by unfold codeLen; omega)]; rfl
theorem dec_1778 : (image.code[1778]?).bind decodeInstruction = some (.base (.LD .x12 .x5 (96 : BitVec 12))) := by rw [root_getElem?_eq 1778 (by unfold codeLen; omega)]; rfl
theorem dec_1779 : (image.code[1779]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1779 (by unfold codeLen; omega)]; rfl
theorem dec_1780 : (image.code[1780]?).bind decodeInstruction = some (.base (.JAL .x1 (2090636 : BitVec 21))) := by rw [root_getElem?_eq 1780 (by unfold codeLen; omega)]; rfl
theorem dec_1781 : (image.code[1781]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1781 (by unfold codeLen; omega)]; rfl
theorem dec_1782 : (image.code[1782]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1782 (by unfold codeLen; omega)]; rfl
theorem dec_1783 : (image.code[1783]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1783 (by unfold codeLen; omega)]; rfl
theorem dec_1784 : (image.code[1784]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1784 (by unfold codeLen; omega)]; rfl
theorem dec_1785 : (image.code[1785]?).bind decodeInstruction = some (.base (.LD .x11 .x11 (104 : BitVec 12))) := by rw [root_getElem?_eq 1785 (by unfold codeLen; omega)]; rfl
theorem dec_1786 : (image.code[1786]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1786 (by unfold codeLen; omega)]; rfl
theorem dec_1787 : (image.code[1787]?).bind decodeInstruction = some (.base (.JAL .x1 (2090728 : BitVec 21))) := by rw [root_getElem?_eq 1787 (by unfold codeLen; omega)]; rfl
theorem dec_1788 : (image.code[1788]?).bind decodeInstruction = some (.base (.BGE .x10 .x0 (60 : BitVec 13))) := by rw [root_getElem?_eq 1788 (by unfold codeLen; omega)]; rfl
theorem dec_1789 : (image.code[1789]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1789 (by unfold codeLen; omega)]; rfl
theorem dec_1790 : (image.code[1790]?).bind decodeInstruction = some (.base (.LD .x10 .x10 (104 : BitVec 12))) := by rw [root_getElem?_eq 1790 (by unfold codeLen; omega)]; rfl
theorem dec_1791 : (image.code[1791]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1791 (by unfold codeLen; omega)]; rfl
theorem dec_1792 : (image.code[1792]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1792 (by unfold codeLen; omega)]; rfl
theorem dec_1793 : (image.code[1793]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1793 (by unfold codeLen; omega)]; rfl
theorem dec_1794 : (image.code[1794]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1794 (by unfold codeLen; omega)]; rfl
theorem dec_1795 : (image.code[1795]?).bind decodeInstruction = some (.base (.JAL .x1 (2090368 : BitVec 21))) := by rw [root_getElem?_eq 1795 (by unfold codeLen; omega)]; rfl
theorem dec_1796 : (image.code[1796]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1796 (by unfold codeLen; omega)]; rfl
theorem dec_1797 : (image.code[1797]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1797 (by unfold codeLen; omega)]; rfl
theorem dec_1798 : (image.code[1798]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (40 : BitVec 12))) := by rw [root_getElem?_eq 1798 (by unfold codeLen; omega)]; rfl
theorem dec_1799 : (image.code[1799]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (72 : BitVec 12))) := by rw [root_getElem?_eq 1799 (by unfold codeLen; omega)]; rfl
theorem dec_1800 : (image.code[1800]?).bind decodeInstruction = some (.base (.LD .x11 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1800 (by unfold codeLen; omega)]; rfl
theorem dec_1801 : (image.code[1801]?).bind decodeInstruction = some (.base (.LD .x12 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 1801 (by unfold codeLen; omega)]; rfl
theorem dec_1802 : (image.code[1802]?).bind decodeInstruction = some (.base (.JAL .x1 (2090340 : BitVec 21))) := by rw [root_getElem?_eq 1802 (by unfold codeLen; omega)]; rfl
theorem dec_1803 : (image.code[1803]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1803 (by unfold codeLen; omega)]; rfl
theorem dec_1804 : (image.code[1804]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1804 (by unfold codeLen; omega)]; rfl
theorem dec_1805 : (image.code[1805]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1805 (by unfold codeLen; omega)]; rfl
theorem dec_1806 : (image.code[1806]?).bind decodeInstruction = some (.base (.SLLI .x29 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 1806 (by unfold codeLen; omega)]; rfl
theorem dec_1807 : (image.code[1807]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 1807 (by unfold codeLen; omega)]; rfl
theorem dec_1808 : (image.code[1808]?).bind decodeInstruction = some (.base (.LD .x28 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 1808 (by unfold codeLen; omega)]; rfl
theorem dec_1809 : (image.code[1809]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 1809 (by unfold codeLen; omega)]; rfl
theorem dec_1810 : (image.code[1810]?).bind decodeInstruction = some (.base (.SD .x7 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 1810 (by unfold codeLen; omega)]; rfl
theorem dec_1811 : (image.code[1811]?).bind decodeInstruction = some (.base (.JAL .x0 (2096496 : BitVec 21))) := by rw [root_getElem?_eq 1811 (by unfold codeLen; omega)]; rfl
theorem dec_1812 : (image.code[1812]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1812 (by unfold codeLen; omega)]; rfl
theorem dec_1813 : (image.code[1813]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1813 (by unfold codeLen; omega)]; rfl
theorem dec_1814 : (image.code[1814]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 1814 (by unfold codeLen; omega)]; rfl
theorem dec_1815 : (image.code[1815]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (1 : BitVec 12))) := by rw [root_getElem?_eq 1815 (by unfold codeLen; omega)]; rfl
theorem dec_1816 : (image.code[1816]?).bind decodeInstruction = some (.base (.BGE .x6 .x7 (12 : BitVec 13))) := by rw [root_getElem?_eq 1816 (by unfold codeLen; omega)]; rfl
theorem dec_1817 : (image.code[1817]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (24 : BitVec 12))) := by rw [root_getElem?_eq 1817 (by unfold codeLen; omega)]; rfl
theorem dec_1818 : (image.code[1818]?).bind decodeInstruction = some (.base (.JAL .x0 (2097092 : BitVec 21))) := by rw [root_getElem?_eq 1818 (by unfold codeLen; omega)]; rfl
theorem dec_1819 : (image.code[1819]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1819 (by unfold codeLen; omega)]; rfl
theorem dec_1820 : (image.code[1820]?).bind decodeInstruction = some (.base (.LD .x1 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 1820 (by unfold codeLen; omega)]; rfl
theorem dec_1821 : (image.code[1821]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 1821 (by unfold codeLen; omega)]; rfl
theorem dec_1822 : (image.code[1822]?).bind decodeInstruction = some (.base (.MUL .x5 .x10 .x27)) := by rw [root_getElem?_eq 1822 (by unfold codeLen; omega)]; rfl
theorem dec_1823 : (image.code[1823]?).bind decodeInstruction = some (.base (.ADD .x5 .x19 .x5)) := by rw [root_getElem?_eq 1823 (by unfold codeLen; omega)]; rfl
theorem dec_1824 : (image.code[1824]?).bind decodeInstruction = some (.base (.MUL .x6 .x11 .x27)) := by rw [root_getElem?_eq 1824 (by unfold codeLen; omega)]; rfl
theorem dec_1825 : (image.code[1825]?).bind decodeInstruction = some (.base (.ADD .x6 .x19 .x6)) := by rw [root_getElem?_eq 1825 (by unfold codeLen; omega)]; rfl
theorem dec_1826 : (image.code[1826]?).bind decodeInstruction = some (.base (.ADD .x7 .x5 .x27)) := by rw [root_getElem?_eq 1826 (by unfold codeLen; omega)]; rfl
theorem dec_1827 : (image.code[1827]?).bind decodeInstruction = some (.base (.BGE .x5 .x7 (32 : BitVec 13))) := by rw [root_getElem?_eq 1827 (by unfold codeLen; omega)]; rfl
theorem dec_1828 : (image.code[1828]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 1828 (by unfold codeLen; omega)]; rfl
theorem dec_1829 : (image.code[1829]?).bind decodeInstruction = some (.base (.LD .x29 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 1829 (by unfold codeLen; omega)]; rfl
theorem dec_1830 : (image.code[1830]?).bind decodeInstruction = some (.base (.SD .x5 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 1830 (by unfold codeLen; omega)]; rfl
theorem dec_1831 : (image.code[1831]?).bind decodeInstruction = some (.base (.SD .x6 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 1831 (by unfold codeLen; omega)]; rfl
theorem dec_1832 : (image.code[1832]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (8 : BitVec 12))) := by rw [root_getElem?_eq 1832 (by unfold codeLen; omega)]; rfl
theorem dec_1833 : (image.code[1833]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (8 : BitVec 12))) := by rw [root_getElem?_eq 1833 (by unfold codeLen; omega)]; rfl
theorem dec_1834 : (image.code[1834]?).bind decodeInstruction = some (.base (.JAL .x0 (2097124 : BitVec 21))) := by rw [root_getElem?_eq 1834 (by unfold codeLen; omega)]; rfl
theorem dec_1835 : (image.code[1835]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 1835 (by unfold codeLen; omega)]; rfl
theorem dec_1836 : (image.code[1836]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (8 : BitVec 12))) := by rw [root_getElem?_eq 1836 (by unfold codeLen; omega)]; rfl
theorem dec_1837 : (image.code[1837]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (64 : BitVec 12))) := by rw [root_getElem?_eq 1837 (by unfold codeLen; omega)]; rfl
theorem dec_1838 : (image.code[1838]?).bind decodeInstruction = some (.base (.SD .x21 .x11 (72 : BitVec 12))) := by rw [root_getElem?_eq 1838 (by unfold codeLen; omega)]; rfl
theorem dec_1839 : (image.code[1839]?).bind decodeInstruction = some (.base (.SD .x21 .x12 (80 : BitVec 12))) := by rw [root_getElem?_eq 1839 (by unfold codeLen; omega)]; rfl
theorem dec_1840 : (image.code[1840]?).bind decodeInstruction = some (.base (.SD .x21 .x0 (88 : BitVec 12))) := by rw [root_getElem?_eq 1840 (by unfold codeLen; omega)]; rfl
theorem dec_1841 : (image.code[1841]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (88 : BitVec 12))) := by rw [root_getElem?_eq 1841 (by unfold codeLen; omega)]; rfl
theorem dec_1842 : (image.code[1842]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (252 : BitVec 13))) := by rw [root_getElem?_eq 1842 (by unfold codeLen; omega)]; rfl
theorem dec_1843 : (image.code[1843]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 1843 (by unfold codeLen; omega)]; rfl
theorem dec_1844 : (image.code[1844]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x27)) := by rw [root_getElem?_eq 1844 (by unfold codeLen; omega)]; rfl
theorem dec_1845 : (image.code[1845]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (80 : BitVec 12))) := by rw [root_getElem?_eq 1845 (by unfold codeLen; omega)]; rfl
theorem dec_1846 : (image.code[1846]?).bind decodeInstruction = some (.base (.MUL .x7 .x5 .x7)) := by rw [root_getElem?_eq 1846 (by unfold codeLen; omega)]; rfl
theorem dec_1847 : (image.code[1847]?).bind decodeInstruction = some (.base (.ADD .x11 .x19 .x6)) := by rw [root_getElem?_eq 1847 (by unfold codeLen; omega)]; rfl
theorem dec_1848 : (image.code[1848]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x7)) := by rw [root_getElem?_eq 1848 (by unfold codeLen; omega)]; rfl
theorem dec_1849 : (image.code[1849]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1849 (by unfold codeLen; omega)]; rfl
theorem dec_1850 : (image.code[1850]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1850 (by unfold codeLen; omega)]; rfl
theorem dec_1851 : (image.code[1851]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1851 (by unfold codeLen; omega)]; rfl
theorem dec_1852 : (image.code[1852]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (10 : BitVec 12))) := by rw [root_getElem?_eq 1852 (by unfold codeLen; omega)]; rfl
theorem dec_1853 : (image.code[1853]?).bind decodeInstruction = some (.base (.JAL .x1 (2090136 : BitVec 21))) := by rw [root_getElem?_eq 1853 (by unfold codeLen; omega)]; rfl
theorem dec_1854 : (image.code[1854]?).bind decodeInstruction = some (.base (.LD .x28 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 1854 (by unfold codeLen; omega)]; rfl
theorem dec_1855 : (image.code[1855]?).bind decodeInstruction = some (.base (.BLT .x28 .x0 (96 : BitVec 13))) := by rw [root_getElem?_eq 1855 (by unfold codeLen; omega)]; rfl
theorem dec_1856 : (image.code[1856]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1856 (by unfold codeLen; omega)]; rfl
theorem dec_1857 : (image.code[1857]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1857 (by unfold codeLen; omega)]; rfl
theorem dec_1858 : (image.code[1858]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1858 (by unfold codeLen; omega)]; rfl
theorem dec_1859 : (image.code[1859]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1859 (by unfold codeLen; omega)]; rfl
theorem dec_1860 : (image.code[1860]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1860 (by unfold codeLen; omega)]; rfl
theorem dec_1861 : (image.code[1861]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1861 (by unfold codeLen; omega)]; rfl
theorem dec_1862 : (image.code[1862]?).bind decodeInstruction = some (.base (.ADDI .x12 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 1862 (by unfold codeLen; omega)]; rfl
theorem dec_1863 : (image.code[1863]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (10 : BitVec 12))) := by rw [root_getElem?_eq 1863 (by unfold codeLen; omega)]; rfl
theorem dec_1864 : (image.code[1864]?).bind decodeInstruction = some (.base (.JAL .x1 (2092724 : BitVec 21))) := by rw [root_getElem?_eq 1864 (by unfold codeLen; omega)]; rfl
theorem dec_1865 : (image.code[1865]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (88 : BitVec 12))) := by rw [root_getElem?_eq 1865 (by unfold codeLen; omega)]; rfl
theorem dec_1866 : (image.code[1866]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1866 (by unfold codeLen; omega)]; rfl
theorem dec_1867 : (image.code[1867]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x27)) := by rw [root_getElem?_eq 1867 (by unfold codeLen; omega)]; rfl
theorem dec_1868 : (image.code[1868]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (80 : BitVec 12))) := by rw [root_getElem?_eq 1868 (by unfold codeLen; omega)]; rfl
theorem dec_1869 : (image.code[1869]?).bind decodeInstruction = some (.base (.MUL .x7 .x5 .x7)) := by rw [root_getElem?_eq 1869 (by unfold codeLen; omega)]; rfl
theorem dec_1870 : (image.code[1870]?).bind decodeInstruction = some (.base (.ADD .x10 .x19 .x6)) := by rw [root_getElem?_eq 1870 (by unfold codeLen; omega)]; rfl
theorem dec_1871 : (image.code[1871]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by rw [root_getElem?_eq 1871 (by unfold codeLen; omega)]; rfl
theorem dec_1872 : (image.code[1872]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1872 (by unfold codeLen; omega)]; rfl
theorem dec_1873 : (image.code[1873]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1873 (by unfold codeLen; omega)]; rfl
theorem dec_1874 : (image.code[1874]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1874 (by unfold codeLen; omega)]; rfl
theorem dec_1875 : (image.code[1875]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1875 (by unfold codeLen; omega)]; rfl
theorem dec_1876 : (image.code[1876]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (10 : BitVec 12))) := by rw [root_getElem?_eq 1876 (by unfold codeLen; omega)]; rfl
theorem dec_1877 : (image.code[1877]?).bind decodeInstruction = some (.base (.JAL .x1 (2090176 : BitVec 21))) := by rw [root_getElem?_eq 1877 (by unfold codeLen; omega)]; rfl
theorem dec_1878 : (image.code[1878]?).bind decodeInstruction = some (.base (.JAL .x0 (92 : BitVec 21))) := by rw [root_getElem?_eq 1878 (by unfold codeLen; omega)]; rfl
theorem dec_1879 : (image.code[1879]?).bind decodeInstruction = some (.base (.SUB .x12 .x0 .x28)) := by rw [root_getElem?_eq 1879 (by unfold codeLen; omega)]; rfl
theorem dec_1880 : (image.code[1880]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1880 (by unfold codeLen; omega)]; rfl
theorem dec_1881 : (image.code[1881]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1881 (by unfold codeLen; omega)]; rfl
theorem dec_1882 : (image.code[1882]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1882 (by unfold codeLen; omega)]; rfl
theorem dec_1883 : (image.code[1883]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1883 (by unfold codeLen; omega)]; rfl
theorem dec_1884 : (image.code[1884]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1884 (by unfold codeLen; omega)]; rfl
theorem dec_1885 : (image.code[1885]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1885 (by unfold codeLen; omega)]; rfl
theorem dec_1886 : (image.code[1886]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (10 : BitVec 12))) := by rw [root_getElem?_eq 1886 (by unfold codeLen; omega)]; rfl
theorem dec_1887 : (image.code[1887]?).bind decodeInstruction = some (.base (.JAL .x1 (2092632 : BitVec 21))) := by rw [root_getElem?_eq 1887 (by unfold codeLen; omega)]; rfl
theorem dec_1888 : (image.code[1888]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (88 : BitVec 12))) := by rw [root_getElem?_eq 1888 (by unfold codeLen; omega)]; rfl
theorem dec_1889 : (image.code[1889]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1889 (by unfold codeLen; omega)]; rfl
theorem dec_1890 : (image.code[1890]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x27)) := by rw [root_getElem?_eq 1890 (by unfold codeLen; omega)]; rfl
theorem dec_1891 : (image.code[1891]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (80 : BitVec 12))) := by rw [root_getElem?_eq 1891 (by unfold codeLen; omega)]; rfl
theorem dec_1892 : (image.code[1892]?).bind decodeInstruction = some (.base (.MUL .x7 .x5 .x7)) := by rw [root_getElem?_eq 1892 (by unfold codeLen; omega)]; rfl
theorem dec_1893 : (image.code[1893]?).bind decodeInstruction = some (.base (.ADD .x10 .x19 .x6)) := by rw [root_getElem?_eq 1893 (by unfold codeLen; omega)]; rfl
theorem dec_1894 : (image.code[1894]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by rw [root_getElem?_eq 1894 (by unfold codeLen; omega)]; rfl
theorem dec_1895 : (image.code[1895]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1895 (by unfold codeLen; omega)]; rfl
theorem dec_1896 : (image.code[1896]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1896 (by unfold codeLen; omega)]; rfl
theorem dec_1897 : (image.code[1897]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1897 (by unfold codeLen; omega)]; rfl
theorem dec_1898 : (image.code[1898]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1898 (by unfold codeLen; omega)]; rfl
theorem dec_1899 : (image.code[1899]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (10 : BitVec 12))) := by rw [root_getElem?_eq 1899 (by unfold codeLen; omega)]; rfl
theorem dec_1900 : (image.code[1900]?).bind decodeInstruction = some (.base (.JAL .x1 (2090156 : BitVec 21))) := by rw [root_getElem?_eq 1900 (by unfold codeLen; omega)]; rfl
theorem dec_1901 : (image.code[1901]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (88 : BitVec 12))) := by rw [root_getElem?_eq 1901 (by unfold codeLen; omega)]; rfl
theorem dec_1902 : (image.code[1902]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1902 (by unfold codeLen; omega)]; rfl
theorem dec_1903 : (image.code[1903]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (88 : BitVec 12))) := by rw [root_getElem?_eq 1903 (by unfold codeLen; omega)]; rfl
theorem dec_1904 : (image.code[1904]?).bind decodeInstruction = some (.base (.JAL .x0 (2096900 : BitVec 21))) := by rw [root_getElem?_eq 1904 (by unfold codeLen; omega)]; rfl
theorem dec_1905 : (image.code[1905]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (8 : BitVec 12))) := by rw [root_getElem?_eq 1905 (by unfold codeLen; omega)]; rfl
theorem dec_1906 : (image.code[1906]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 1906 (by unfold codeLen; omega)]; rfl
theorem dec_1907 : (image.code[1907]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1907 (by unfold codeLen; omega)]; rfl
theorem dec_1908 : (image.code[1908]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 1908 (by unfold codeLen; omega)]; rfl
theorem dec_1909 : (image.code[1909]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 1909 (by unfold codeLen; omega)]; rfl
theorem dec_1910 : (image.code[1910]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (520 : BitVec 12))) := by rw [root_getElem?_eq 1910 (by unfold codeLen; omega)]; rfl
theorem dec_1911 : (image.code[1911]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 1911 (by unfold codeLen; omega)]; rfl
theorem dec_1912 : (image.code[1912]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 1912 (by unfold codeLen; omega)]; rfl
theorem dec_1913 : (image.code[1913]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (195 : BitVec 12))) := by rw [root_getElem?_eq 1913 (by unfold codeLen; omega)]; rfl
theorem dec_1914 : (image.code[1914]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1914 (by unfold codeLen; omega)]; rfl
theorem dec_1915 : (image.code[1915]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 1915 (by unfold codeLen; omega)]; rfl
theorem dec_1916 : (image.code[1916]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1600 : BitVec 12))) := by rw [root_getElem?_eq 1916 (by unfold codeLen; omega)]; rfl
theorem dec_1917 : (image.code[1917]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1600 : BitVec 12))) := by rw [root_getElem?_eq 1917 (by unfold codeLen; omega)]; rfl
theorem dec_1918 : (image.code[1918]?).bind decodeInstruction = some (.base (.JALR .x0 .x3 (0 : BitVec 12))) := by rw [root_getElem?_eq 1918 (by unfold codeLen; omega)]; rfl
theorem dec_1919 : (image.code[1919]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1919 (by unfold codeLen; omega)]; rfl
theorem dec_1920 : (image.code[1920]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 1920 (by unfold codeLen; omega)]; rfl
theorem dec_1921 : (image.code[1921]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 1921 (by unfold codeLen; omega)]; rfl
theorem dec_1922 : (image.code[1922]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (520 : BitVec 12))) := by rw [root_getElem?_eq 1922 (by unfold codeLen; omega)]; rfl
theorem dec_1923 : (image.code[1923]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 1923 (by unfold codeLen; omega)]; rfl
theorem dec_1924 : (image.code[1924]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 1924 (by unfold codeLen; omega)]; rfl
theorem dec_1925 : (image.code[1925]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (195 : BitVec 12))) := by rw [root_getElem?_eq 1925 (by unfold codeLen; omega)]; rfl
theorem dec_1926 : (image.code[1926]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1926 (by unfold codeLen; omega)]; rfl
theorem dec_1927 : (image.code[1927]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 1927 (by unfold codeLen; omega)]; rfl
theorem dec_1928 : (image.code[1928]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1600 : BitVec 12))) := by rw [root_getElem?_eq 1928 (by unfold codeLen; omega)]; rfl
theorem dec_1929 : (image.code[1929]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1600 : BitVec 12))) := by rw [root_getElem?_eq 1929 (by unfold codeLen; omega)]; rfl
theorem dec_1930 : (image.code[1930]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (192 : BitVec 12))) := by rw [root_getElem?_eq 1930 (by unfold codeLen; omega)]; rfl
theorem dec_1931 : (image.code[1931]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1931 (by unfold codeLen; omega)]; rfl
theorem dec_1932 : (image.code[1932]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (80 : BitVec 12))) := by rw [root_getElem?_eq 1932 (by unfold codeLen; omega)]; rfl
theorem dec_1933 : (image.code[1933]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x7)) := by rw [root_getElem?_eq 1933 (by unfold codeLen; omega)]; rfl
theorem dec_1934 : (image.code[1934]?).bind decodeInstruction = some (.base (.ADD .x6 .x5 .x6)) := by rw [root_getElem?_eq 1934 (by unfold codeLen; omega)]; rfl
theorem dec_1935 : (image.code[1935]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (256 : BitVec 12))) := by rw [root_getElem?_eq 1935 (by unfold codeLen; omega)]; rfl
theorem dec_1936 : (image.code[1936]?).bind decodeInstruction = some (.base (.JALR .x0 .x3 (0 : BitVec 12))) := by rw [root_getElem?_eq 1936 (by unfold codeLen; omega)]; rfl
theorem dec_1937 : (image.code[1937]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (192 : BitVec 12))) := by rw [root_getElem?_eq 1937 (by unfold codeLen; omega)]; rfl
theorem dec_1938 : (image.code[1938]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1938 (by unfold codeLen; omega)]; rfl
theorem dec_1939 : (image.code[1939]?).bind decodeInstruction = some (.base (.ADDI .x29 .x5 (256 : BitVec 12))) := by rw [root_getElem?_eq 1939 (by unfold codeLen; omega)]; rfl
theorem dec_1940 : (image.code[1940]?).bind decodeInstruction = some (.base (.BGE .x28 .x6 (48 : BitVec 13))) := by rw [root_getElem?_eq 1940 (by unfold codeLen; omega)]; rfl
theorem dec_1941 : (image.code[1941]?).bind decodeInstruction = some (.base (.LD .x30 .x29 (16 : BitVec 12))) := by rw [root_getElem?_eq 1941 (by unfold codeLen; omega)]; rfl
theorem dec_1942 : (image.code[1942]?).bind decodeInstruction = some (.base (.BEQ .x7 .x30 (20 : BitVec 13))) := by rw [root_getElem?_eq 1942 (by unfold codeLen; omega)]; rfl
theorem dec_1943 : (image.code[1943]?).bind decodeInstruction = some (.base (.LD .x30 .x29 (40 : BitVec 12))) := by rw [root_getElem?_eq 1943 (by unfold codeLen; omega)]; rfl
theorem dec_1944 : (image.code[1944]?).bind decodeInstruction = some (.base (.BEQ .x7 .x30 (12 : BitVec 13))) := by rw [root_getElem?_eq 1944 (by unfold codeLen; omega)]; rfl
theorem dec_1945 : (image.code[1945]?).bind decodeInstruction = some (.base (.LD .x30 .x29 (24 : BitVec 12))) := by rw [root_getElem?_eq 1945 (by unfold codeLen; omega)]; rfl
theorem dec_1946 : (image.code[1946]?).bind decodeInstruction = some (.base (.BNE .x7 .x30 (12 : BitVec 13))) := by rw [root_getElem?_eq 1946 (by unfold codeLen; omega)]; rfl
theorem dec_1947 : (image.code[1947]?).bind decodeInstruction = some (.base (.ADDI .x31 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1947 (by unfold codeLen; omega)]; rfl
theorem dec_1948 : (image.code[1948]?).bind decodeInstruction = some (.base (.SD .x29 .x31 (64 : BitVec 12))) := by rw [root_getElem?_eq 1948 (by unfold codeLen; omega)]; rfl
theorem dec_1949 : (image.code[1949]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 1949 (by unfold codeLen; omega)]; rfl
theorem dec_1950 : (image.code[1950]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (80 : BitVec 12))) := by rw [root_getElem?_eq 1950 (by unfold codeLen; omega)]; rfl
theorem dec_1951 : (image.code[1951]?).bind decodeInstruction = some (.base (.JAL .x0 (2097108 : BitVec 21))) := by rw [root_getElem?_eq 1951 (by unfold codeLen; omega)]; rfl
theorem dec_1952 : (image.code[1952]?).bind decodeInstruction = some (.base (.JALR .x0 .x4 (0 : BitVec 12))) := by rw [root_getElem?_eq 1952 (by unfold codeLen; omega)]; rfl
theorem dec_1953 : (image.code[1953]?).bind decodeInstruction = some (.base (.JAL .x3 (2096968 : BitVec 21))) := by rw [root_getElem?_eq 1953 (by unfold codeLen; omega)]; rfl
theorem dec_1954 : (image.code[1954]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1954 (by unfold codeLen; omega)]; rfl
theorem dec_1955 : (image.code[1955]?).bind decodeInstruction = some (.base (.JAL .x4 (2097080 : BitVec 21))) := by rw [root_getElem?_eq 1955 (by unfold codeLen; omega)]; rfl
theorem dec_1956 : (image.code[1956]?).bind decodeInstruction = some (.base (.ADDI .x5 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 1956 (by unfold codeLen; omega)]; rfl
theorem dec_1957 : (image.code[1957]?).bind decodeInstruction = some (.base (.JALR .x0 .x2 (0 : BitVec 12))) := by rw [root_getElem?_eq 1957 (by unfold codeLen; omega)]; rfl
theorem dec_1958 : (image.code[1958]?).bind decodeInstruction = some (.base (.JAL .x3 (2096948 : BitVec 21))) := by rw [root_getElem?_eq 1958 (by unfold codeLen; omega)]; rfl
theorem dec_1959 : (image.code[1959]?).bind decodeInstruction = some (.base (.SD .x5 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 1959 (by unfold codeLen; omega)]; rfl
theorem dec_1960 : (image.code[1960]?).bind decodeInstruction = some (.base (.SD .x5 .x10 (24 : BitVec 12))) := by rw [root_getElem?_eq 1960 (by unfold codeLen; omega)]; rfl
theorem dec_1961 : (image.code[1961]?).bind decodeInstruction = some (.base (.SD .x5 .x11 (32 : BitVec 12))) := by rw [root_getElem?_eq 1961 (by unfold codeLen; omega)]; rfl
theorem dec_1962 : (image.code[1962]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (104 : BitVec 12))) := by rw [root_getElem?_eq 1962 (by unfold codeLen; omega)]; rfl
theorem dec_1963 : (image.code[1963]?).bind decodeInstruction = some (.base (.LD .x6 .x6 (72 : BitVec 12))) := by rw [root_getElem?_eq 1963 (by unfold codeLen; omega)]; rfl
theorem dec_1964 : (image.code[1964]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1964 (by unfold codeLen; omega)]; rfl
theorem dec_1965 : (image.code[1965]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1965 (by unfold codeLen; omega)]; rfl
theorem dec_1966 : (image.code[1966]?).bind decodeInstruction = some (.base (.BGE .x28 .x11 (32 : BitVec 13))) := by rw [root_getElem?_eq 1966 (by unfold codeLen; omega)]; rfl
theorem dec_1967 : (image.code[1967]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 1967 (by unfold codeLen; omega)]; rfl
theorem dec_1968 : (image.code[1968]?).bind decodeInstruction = some (.base (.ADD .x30 .x6 .x29)) := by rw [root_getElem?_eq 1968 (by unfold codeLen; omega)]; rfl
theorem dec_1969 : (image.code[1969]?).bind decodeInstruction = some (.base (.LD .x31 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 1969 (by unfold codeLen; omega)]; rfl
theorem dec_1970 : (image.code[1970]?).bind decodeInstruction = some (.base (.ADD .x30 .x7 .x29)) := by rw [root_getElem?_eq 1970 (by unfold codeLen; omega)]; rfl
theorem dec_1971 : (image.code[1971]?).bind decodeInstruction = some (.base (.SD .x30 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 1971 (by unfold codeLen; omega)]; rfl
theorem dec_1972 : (image.code[1972]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 1972 (by unfold codeLen; omega)]; rfl
theorem dec_1973 : (image.code[1973]?).bind decodeInstruction = some (.base (.JAL .x0 (2097124 : BitVec 21))) := by rw [root_getElem?_eq 1973 (by unfold codeLen; omega)]; rfl
theorem dec_1974 : (image.code[1974]?).bind decodeInstruction = some (.base (.ADDI .x28 .x11 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1974 (by unfold codeLen; omega)]; rfl
theorem dec_1975 : (image.code[1975]?).bind decodeInstruction = some (.base (.SD .x5 .x28 (40 : BitVec 12))) := by rw [root_getElem?_eq 1975 (by unfold codeLen; omega)]; rfl
theorem dec_1976 : (image.code[1976]?).bind decodeInstruction = some (.base (.JAL .x3 (2096876 : BitVec 21))) := by rw [root_getElem?_eq 1976 (by unfold codeLen; omega)]; rfl
theorem dec_1977 : (image.code[1977]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 1977 (by unfold codeLen; omega)]; rfl
theorem dec_1978 : (image.code[1978]?).bind decodeInstruction = some (.base (.BGE .x0 .x28 (164 : BitVec 13))) := by rw [root_getElem?_eq 1978 (by unfold codeLen; omega)]; rfl
theorem dec_1979 : (image.code[1979]?).bind decodeInstruction = some (.base (.JAL .x3 (2096864 : BitVec 21))) := by rw [root_getElem?_eq 1979 (by unfold codeLen; omega)]; rfl
theorem dec_1980 : (image.code[1980]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 1980 (by unfold codeLen; omega)]; rfl
theorem dec_1981 : (image.code[1981]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1981 (by unfold codeLen; omega)]; rfl
theorem dec_1982 : (image.code[1982]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 1982 (by unfold codeLen; omega)]; rfl
theorem dec_1983 : (image.code[1983]?).bind decodeInstruction = some (.base (.ADD .x30 .x7 .x29)) := by rw [root_getElem?_eq 1983 (by unfold codeLen; omega)]; rfl
theorem dec_1984 : (image.code[1984]?).bind decodeInstruction = some (.base (.LD .x31 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 1984 (by unfold codeLen; omega)]; rfl
theorem dec_1985 : (image.code[1985]?).bind decodeInstruction = some (.base (.BEQ .x31 .x0 (116 : BitVec 13))) := by rw [root_getElem?_eq 1985 (by unfold codeLen; omega)]; rfl
theorem dec_1986 : (image.code[1986]?).bind decodeInstruction = some (.base (.LD .x29 .x30 (4088 : BitVec 12))) := by rw [root_getElem?_eq 1986 (by unfold codeLen; omega)]; rfl
theorem dec_1987 : (image.code[1987]?).bind decodeInstruction = some (.base (.BEQ .x29 .x0 (80 : BitVec 13))) := by rw [root_getElem?_eq 1987 (by unfold codeLen; omega)]; rfl
theorem dec_1988 : (image.code[1988]?).bind decodeInstruction = some (.base (.ADDI .x13 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 1988 (by unfold codeLen; omega)]; rfl
theorem dec_1989 : (image.code[1989]?).bind decodeInstruction = some (.base (.BGE .x13 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 1989 (by unfold codeLen; omega)]; rfl
theorem dec_1990 : (image.code[1990]?).bind decodeInstruction = some (.base (.SUB .x13 .x0 .x13)) := by rw [root_getElem?_eq 1990 (by unfold codeLen; omega)]; rfl
theorem dec_1991 : (image.code[1991]?).bind decodeInstruction = some (.base (.ADDI .x14 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 1991 (by unfold codeLen; omega)]; rfl
theorem dec_1992 : (image.code[1992]?).bind decodeInstruction = some (.base (.BGE .x14 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 1992 (by unfold codeLen; omega)]; rfl
theorem dec_1993 : (image.code[1993]?).bind decodeInstruction = some (.base (.SUB .x14 .x0 .x14)) := by rw [root_getElem?_eq 1993 (by unfold codeLen; omega)]; rfl
theorem dec_1994 : (image.code[1994]?).bind decodeInstruction = some (.base (.BLT .x14 .x13 (52 : BitVec 13))) := by rw [root_getElem?_eq 1994 (by unfold codeLen; omega)]; rfl
theorem dec_1995 : (image.code[1995]?).bind decodeInstruction = some (.base (.DIVU .x12 .x14 .x13)) := by rw [root_getElem?_eq 1995 (by unfold codeLen; omega)]; rfl
theorem dec_1996 : (image.code[1996]?).bind decodeInstruction = some (.base (.XOR .x15 .x31 .x29)) := by rw [root_getElem?_eq 1996 (by unfold codeLen; omega)]; rfl
theorem dec_1997 : (image.code[1997]?).bind decodeInstruction = some (.base (.BGE .x15 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 1997 (by unfold codeLen; omega)]; rfl
theorem dec_1998 : (image.code[1998]?).bind decodeInstruction = some (.base (.SUB .x12 .x0 .x12)) := by rw [root_getElem?_eq 1998 (by unfold codeLen; omega)]; rfl
theorem dec_1999 : (image.code[1999]?).bind decodeInstruction = some (.base (.MUL .x15 .x12 .x29)) := by rw [root_getElem?_eq 1999 (by unfold codeLen; omega)]; rfl

end HermiteSVP.Gen
