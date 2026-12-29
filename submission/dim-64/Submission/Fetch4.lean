import Submission.Code

/-! Decoded RV64IM instruction lemmas [1925..2760] (AS18 exact-SVP oracle & BKZ-44). -/
namespace HermiteSVP.Gen
open Riscv RiscvZkvm.Rv64

theorem dec_1925 : (image.code[1925]?).bind decodeInstruction = some (.base (.ADDI .x31 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1925 (by unfold codeLen; omega)]; rfl
theorem dec_1926 : (image.code[1926]?).bind decodeInstruction = some (.base (.MUL .x28 .x8 .x31)) := by rw [root_getElem?_eq 1926 (by unfold codeLen; omega)]; rfl
theorem dec_1927 : (image.code[1927]?).bind decodeInstruction = some (.base (.SRLI .x28 .x28 (1 : BitVec 6))) := by rw [root_getElem?_eq 1927 (by unfold codeLen; omega)]; rfl
theorem dec_1928 : (image.code[1928]?).bind decodeInstruction = some (.base (.ADDI .x31 .x0 (56 : BitVec 12))) := by rw [root_getElem?_eq 1928 (by unfold codeLen; omega)]; rfl
theorem dec_1929 : (image.code[1929]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x31)) := by rw [root_getElem?_eq 1929 (by unfold codeLen; omega)]; rfl
theorem dec_1930 : (image.code[1930]?).bind decodeInstruction = some (.base (.ADD .x28 .x26 .x28)) := by rw [root_getElem?_eq 1930 (by unfold codeLen; omega)]; rfl
theorem dec_1931 : (image.code[1931]?).bind decodeInstruction = some (.base (.LUI .x31 (2 : BitVec 20))) := by rw [root_getElem?_eq 1931 (by unfold codeLen; omega)]; rfl
theorem dec_1932 : (image.code[1932]?).bind decodeInstruction = some (.base (.ADDI .x31 .x31 (2912 : BitVec 12))) := by rw [root_getElem?_eq 1932 (by unfold codeLen; omega)]; rfl
theorem dec_1933 : (image.code[1933]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x31)) := by rw [root_getElem?_eq 1933 (by unfold codeLen; omega)]; rfl
theorem dec_1934 : (image.code[1934]?).bind decodeInstruction = some (.base (.JALR .x0 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 1934 (by unfold codeLen; omega)]; rfl
theorem dec_1935 : (image.code[1935]?).bind decodeInstruction = some (.base (.JAL .x30 (2097112 : BitVec 21))) := by rw [root_getElem?_eq 1935 (by unfold codeLen; omega)]; rfl
theorem dec_1936 : (image.code[1936]?).bind decodeInstruction = some (.base (.SD .x28 .x1 (1640 : BitVec 12))) := by rw [root_getElem?_eq 1936 (by unfold codeLen; omega)]; rfl
theorem dec_1937 : (image.code[1937]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (1432 : BitVec 12))) := by rw [root_getElem?_eq 1937 (by unfold codeLen; omega)]; rfl
theorem dec_1938 : (image.code[1938]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (120 : BitVec 12))) := by rw [root_getElem?_eq 1938 (by unfold codeLen; omega)]; rfl
theorem dec_1939 : (image.code[1939]?).bind decodeInstruction = some (.base (.BGEU .x5 .x6 (364 : BitVec 13))) := by rw [root_getElem?_eq 1939 (by unfold codeLen; omega)]; rfl
theorem dec_1940 : (image.code[1940]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (1408 : BitVec 12))) := by rw [root_getElem?_eq 1940 (by unfold codeLen; omega)]; rfl
theorem dec_1941 : (image.code[1941]?).bind decodeInstruction = some (.base (.LD .x6 .x28 (1416 : BitVec 12))) := by rw [root_getElem?_eq 1941 (by unfold codeLen; omega)]; rfl
theorem dec_1942 : (image.code[1942]?).bind decodeInstruction = some (.base (.SRLI .x5 .x5 (12 : BitVec 6))) := by rw [root_getElem?_eq 1942 (by unfold codeLen; omega)]; rfl
theorem dec_1943 : (image.code[1943]?).bind decodeInstruction = some (.base (.SLLI .x7 .x6 (52 : BitVec 6))) := by rw [root_getElem?_eq 1943 (by unfold codeLen; omega)]; rfl
theorem dec_1944 : (image.code[1944]?).bind decodeInstruction = some (.base (.OR .x5 .x5 .x7)) := by rw [root_getElem?_eq 1944 (by unfold codeLen; omega)]; rfl
theorem dec_1945 : (image.code[1945]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (1440 : BitVec 12))) := by rw [root_getElem?_eq 1945 (by unfold codeLen; omega)]; rfl
theorem dec_1946 : (image.code[1946]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (1424 : BitVec 12))) := by rw [root_getElem?_eq 1946 (by unfold codeLen; omega)]; rfl
theorem dec_1947 : (image.code[1947]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (12 : BitVec 6))) := by rw [root_getElem?_eq 1947 (by unfold codeLen; omega)]; rfl
theorem dec_1948 : (image.code[1948]?).bind decodeInstruction = some (.base (.SLLI .x7 .x5 (52 : BitVec 6))) := by rw [root_getElem?_eq 1948 (by unfold codeLen; omega)]; rfl
theorem dec_1949 : (image.code[1949]?).bind decodeInstruction = some (.base (.OR .x6 .x6 .x7)) := by rw [root_getElem?_eq 1949 (by unfold codeLen; omega)]; rfl
theorem dec_1950 : (image.code[1950]?).bind decodeInstruction = some (.base (.SD .x28 .x6 (1448 : BitVec 12))) := by rw [root_getElem?_eq 1950 (by unfold codeLen; omega)]; rfl
theorem dec_1951 : (image.code[1951]?).bind decodeInstruction = some (.base (.LD .x6 .x28 (1432 : BitVec 12))) := by rw [root_getElem?_eq 1951 (by unfold codeLen; omega)]; rfl
theorem dec_1952 : (image.code[1952]?).bind decodeInstruction = some (.base (.SRLI .x5 .x5 (12 : BitVec 6))) := by rw [root_getElem?_eq 1952 (by unfold codeLen; omega)]; rfl
theorem dec_1953 : (image.code[1953]?).bind decodeInstruction = some (.base (.SLLI .x7 .x6 (52 : BitVec 6))) := by rw [root_getElem?_eq 1953 (by unfold codeLen; omega)]; rfl
theorem dec_1954 : (image.code[1954]?).bind decodeInstruction = some (.base (.OR .x5 .x5 .x7)) := by rw [root_getElem?_eq 1954 (by unfold codeLen; omega)]; rfl
theorem dec_1955 : (image.code[1955]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (1456 : BitVec 12))) := by rw [root_getElem?_eq 1955 (by unfold codeLen; omega)]; rfl
theorem dec_1956 : (image.code[1956]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (12 : BitVec 6))) := by rw [root_getElem?_eq 1956 (by unfold codeLen; omega)]; rfl
theorem dec_1957 : (image.code[1957]?).bind decodeInstruction = some (.base (.SD .x28 .x6 (1464 : BitVec 12))) := by rw [root_getElem?_eq 1957 (by unfold codeLen; omega)]; rfl
theorem dec_1958 : (image.code[1958]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (1472 : BitVec 12))) := by rw [root_getElem?_eq 1958 (by unfold codeLen; omega)]; rfl
theorem dec_1959 : (image.code[1959]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (1480 : BitVec 12))) := by rw [root_getElem?_eq 1959 (by unfold codeLen; omega)]; rfl
theorem dec_1960 : (image.code[1960]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (1488 : BitVec 12))) := by rw [root_getElem?_eq 1960 (by unfold codeLen; omega)]; rfl
theorem dec_1961 : (image.code[1961]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1961 (by unfold codeLen; omega)]; rfl
theorem dec_1962 : (image.code[1962]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (1496 : BitVec 12))) := by rw [root_getElem?_eq 1962 (by unfold codeLen; omega)]; rfl
theorem dec_1963 : (image.code[1963]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (1504 : BitVec 12))) := by rw [root_getElem?_eq 1963 (by unfold codeLen; omega)]; rfl
theorem dec_1964 : (image.code[1964]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (1512 : BitVec 12))) := by rw [root_getElem?_eq 1964 (by unfold codeLen; omega)]; rfl
theorem dec_1965 : (image.code[1965]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (1520 : BitVec 12))) := by rw [root_getElem?_eq 1965 (by unfold codeLen; omega)]; rfl
theorem dec_1966 : (image.code[1966]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (1528 : BitVec 12))) := by rw [root_getElem?_eq 1966 (by unfold codeLen; omega)]; rfl
theorem dec_1967 : (image.code[1967]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (1632 : BitVec 12))) := by rw [root_getElem?_eq 1967 (by unfold codeLen; omega)]; rfl
theorem dec_1968 : (image.code[1968]?).bind decodeInstruction = some (.base (.JAL .x30 (2096980 : BitVec 21))) := by rw [root_getElem?_eq 1968 (by unfold codeLen; omega)]; rfl
theorem dec_1969 : (image.code[1969]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (1632 : BitVec 12))) := by rw [root_getElem?_eq 1969 (by unfold codeLen; omega)]; rfl
theorem dec_1970 : (image.code[1970]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (21 : BitVec 12))) := by rw [root_getElem?_eq 1970 (by unfold codeLen; omega)]; rfl
theorem dec_1971 : (image.code[1971]?).bind decodeInstruction = some (.base (.BGEU .x5 .x6 (128 : BitVec 13))) := by rw [root_getElem?_eq 1971 (by unfold codeLen; omega)]; rfl
theorem dec_1972 : (image.code[1972]?).bind decodeInstruction = some (.base (.ADDI .x10 .x28 (1536 : BitVec 12))) := by rw [root_getElem?_eq 1972 (by unfold codeLen; omega)]; rfl
theorem dec_1973 : (image.code[1973]?).bind decodeInstruction = some (.base (.ADDI .x11 .x28 (1472 : BitVec 12))) := by rw [root_getElem?_eq 1973 (by unfold codeLen; omega)]; rfl
theorem dec_1974 : (image.code[1974]?).bind decodeInstruction = some (.base (.ADDI .x12 .x28 (1440 : BitVec 12))) := by rw [root_getElem?_eq 1974 (by unfold codeLen; omega)]; rfl
theorem dec_1975 : (image.code[1975]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1975 (by unfold codeLen; omega)]; rfl
theorem dec_1976 : (image.code[1976]?).bind decodeInstruction = some (.base (.ADDI .x14 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1976 (by unfold codeLen; omega)]; rfl
theorem dec_1977 : (image.code[1977]?).bind decodeInstruction = some (.base (.JAL .x1 (2090140 : BitVec 21))) := by rw [root_getElem?_eq 1977 (by unfold codeLen; omega)]; rfl
theorem dec_1978 : (image.code[1978]?).bind decodeInstruction = some (.base (.JAL .x30 (2096940 : BitVec 21))) := by rw [root_getElem?_eq 1978 (by unfold codeLen; omega)]; rfl
theorem dec_1979 : (image.code[1979]?).bind decodeInstruction = some (.base (.ADDI .x10 .x28 (1472 : BitVec 12))) := by rw [root_getElem?_eq 1979 (by unfold codeLen; omega)]; rfl
theorem dec_1980 : (image.code[1980]?).bind decodeInstruction = some (.base (.ADDI .x11 .x28 (1600 : BitVec 12))) := by rw [root_getElem?_eq 1980 (by unfold codeLen; omega)]; rfl
theorem dec_1981 : (image.code[1981]?).bind decodeInstruction = some (.base (.ADDI .x12 .x28 (1560 : BitVec 12))) := by rw [root_getElem?_eq 1981 (by unfold codeLen; omega)]; rfl
theorem dec_1982 : (image.code[1982]?).bind decodeInstruction = some (.base (.ADDI .x13 .x28 (1632 : BitVec 12))) := by rw [root_getElem?_eq 1982 (by unfold codeLen; omega)]; rfl
theorem dec_1983 : (image.code[1983]?).bind decodeInstruction = some (.base (.ADDI .x14 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1983 (by unfold codeLen; omega)]; rfl
theorem dec_1984 : (image.code[1984]?).bind decodeInstruction = some (.base (.ADDI .x15 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1984 (by unfold codeLen; omega)]; rfl
theorem dec_1985 : (image.code[1985]?).bind decodeInstruction = some (.base (.ADDI .x16 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1985 (by unfold codeLen; omega)]; rfl
theorem dec_1986 : (image.code[1986]?).bind decodeInstruction = some (.base (.JAL .x1 (2090556 : BitVec 21))) := by rw [root_getElem?_eq 1986 (by unfold codeLen; omega)]; rfl
theorem dec_1987 : (image.code[1987]?).bind decodeInstruction = some (.base (.JAL .x30 (2096904 : BitVec 21))) := by rw [root_getElem?_eq 1987 (by unfold codeLen; omega)]; rfl
theorem dec_1988 : (image.code[1988]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (1632 : BitVec 12))) := by rw [root_getElem?_eq 1988 (by unfold codeLen; omega)]; rfl
theorem dec_1989 : (image.code[1989]?).bind decodeInstruction = some (.base (.ANDI .x6 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1989 (by unfold codeLen; omega)]; rfl
theorem dec_1990 : (image.code[1990]?).bind decodeInstruction = some (.base (.ADDI .x10 .x28 (1504 : BitVec 12))) := by rw [root_getElem?_eq 1990 (by unfold codeLen; omega)]; rfl
theorem dec_1991 : (image.code[1991]?).bind decodeInstruction = some (.base (.ADDI .x11 .x28 (1504 : BitVec 12))) := by rw [root_getElem?_eq 1991 (by unfold codeLen; omega)]; rfl
theorem dec_1992 : (image.code[1992]?).bind decodeInstruction = some (.base (.ADDI .x12 .x28 (1472 : BitVec 12))) := by rw [root_getElem?_eq 1992 (by unfold codeLen; omega)]; rfl
theorem dec_1993 : (image.code[1993]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1993 (by unfold codeLen; omega)]; rfl
theorem dec_1994 : (image.code[1994]?).bind decodeInstruction = some (.base (.BEQ .x6 .x0 (12 : BitVec 13))) := by rw [root_getElem?_eq 1994 (by unfold codeLen; omega)]; rfl
theorem dec_1995 : (image.code[1995]?).bind decodeInstruction = some (.base (.JAL .x1 (2089776 : BitVec 21))) := by rw [root_getElem?_eq 1995 (by unfold codeLen; omega)]; rfl
theorem dec_1996 : (image.code[1996]?).bind decodeInstruction = some (.base (.JAL .x0 (8 : BitVec 21))) := by rw [root_getElem?_eq 1996 (by unfold codeLen; omega)]; rfl
theorem dec_1997 : (image.code[1997]?).bind decodeInstruction = some (.base (.JAL .x1 (2089696 : BitVec 21))) := by rw [root_getElem?_eq 1997 (by unfold codeLen; omega)]; rfl
theorem dec_1998 : (image.code[1998]?).bind decodeInstruction = some (.base (.JAL .x30 (2096860 : BitVec 21))) := by rw [root_getElem?_eq 1998 (by unfold codeLen; omega)]; rfl
theorem dec_1999 : (image.code[1999]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (1632 : BitVec 12))) := by rw [root_getElem?_eq 1999 (by unfold codeLen; omega)]; rfl
theorem dec_2000 : (image.code[2000]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2000 (by unfold codeLen; omega)]; rfl
theorem dec_2001 : (image.code[2001]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (1632 : BitVec 12))) := by rw [root_getElem?_eq 2001 (by unfold codeLen; omega)]; rfl
theorem dec_2002 : (image.code[2002]?).bind decodeInstruction = some (.base (.JAL .x0 (2097016 : BitVec 21))) := by rw [root_getElem?_eq 2002 (by unfold codeLen; omega)]; rfl
theorem dec_2003 : (image.code[2003]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (1632 : BitVec 12))) := by rw [root_getElem?_eq 2003 (by unfold codeLen; omega)]; rfl
theorem dec_2004 : (image.code[2004]?).bind decodeInstruction = some (.base (.JAL .x30 (2096836 : BitVec 21))) := by rw [root_getElem?_eq 2004 (by unfold codeLen; omega)]; rfl
theorem dec_2005 : (image.code[2005]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (1632 : BitVec 12))) := by rw [root_getElem?_eq 2005 (by unfold codeLen; omega)]; rfl
theorem dec_2006 : (image.code[2006]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (12 : BitVec 12))) := by rw [root_getElem?_eq 2006 (by unfold codeLen; omega)]; rfl
theorem dec_2007 : (image.code[2007]?).bind decodeInstruction = some (.base (.BGEU .x5 .x6 (68 : BitVec 13))) := by rw [root_getElem?_eq 2007 (by unfold codeLen; omega)]; rfl
theorem dec_2008 : (image.code[2008]?).bind decodeInstruction = some (.base (.ADDI .x10 .x28 (1536 : BitVec 12))) := by rw [root_getElem?_eq 2008 (by unfold codeLen; omega)]; rfl
theorem dec_2009 : (image.code[2009]?).bind decodeInstruction = some (.base (.ADDI .x11 .x28 (1504 : BitVec 12))) := by rw [root_getElem?_eq 2009 (by unfold codeLen; omega)]; rfl
theorem dec_2010 : (image.code[2010]?).bind decodeInstruction = some (.base (.ADDI .x12 .x28 (1504 : BitVec 12))) := by rw [root_getElem?_eq 2010 (by unfold codeLen; omega)]; rfl
theorem dec_2011 : (image.code[2011]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 2011 (by unfold codeLen; omega)]; rfl
theorem dec_2012 : (image.code[2012]?).bind decodeInstruction = some (.base (.ADDI .x14 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2012 (by unfold codeLen; omega)]; rfl
theorem dec_2013 : (image.code[2013]?).bind decodeInstruction = some (.base (.JAL .x1 (2089996 : BitVec 21))) := by rw [root_getElem?_eq 2013 (by unfold codeLen; omega)]; rfl
theorem dec_2014 : (image.code[2014]?).bind decodeInstruction = some (.base (.JAL .x30 (2096796 : BitVec 21))) := by rw [root_getElem?_eq 2014 (by unfold codeLen; omega)]; rfl
theorem dec_2015 : (image.code[2015]?).bind decodeInstruction = some (.base (.ADDI .x10 .x28 (1504 : BitVec 12))) := by rw [root_getElem?_eq 2015 (by unfold codeLen; omega)]; rfl
theorem dec_2016 : (image.code[2016]?).bind decodeInstruction = some (.base (.ADDI .x11 .x28 (1560 : BitVec 12))) := by rw [root_getElem?_eq 2016 (by unfold codeLen; omega)]; rfl
theorem dec_2017 : (image.code[2017]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 2017 (by unfold codeLen; omega)]; rfl
theorem dec_2018 : (image.code[2018]?).bind decodeInstruction = some (.base (.JAL .x1 (2089476 : BitVec 21))) := by rw [root_getElem?_eq 2018 (by unfold codeLen; omega)]; rfl
theorem dec_2019 : (image.code[2019]?).bind decodeInstruction = some (.base (.JAL .x30 (2096776 : BitVec 21))) := by rw [root_getElem?_eq 2019 (by unfold codeLen; omega)]; rfl
theorem dec_2020 : (image.code[2020]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (1632 : BitVec 12))) := by rw [root_getElem?_eq 2020 (by unfold codeLen; omega)]; rfl
theorem dec_2021 : (image.code[2021]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2021 (by unfold codeLen; omega)]; rfl
theorem dec_2022 : (image.code[2022]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (1632 : BitVec 12))) := by rw [root_getElem?_eq 2022 (by unfold codeLen; omega)]; rfl
theorem dec_2023 : (image.code[2023]?).bind decodeInstruction = some (.base (.JAL .x0 (2097076 : BitVec 21))) := by rw [root_getElem?_eq 2023 (by unfold codeLen; omega)]; rfl
theorem dec_2024 : (image.code[2024]?).bind decodeInstruction = some (.base (.LD .x10 .x28 (1504 : BitVec 12))) := by rw [root_getElem?_eq 2024 (by unfold codeLen; omega)]; rfl
theorem dec_2025 : (image.code[2025]?).bind decodeInstruction = some (.base (.LD .x11 .x28 (1512 : BitVec 12))) := by rw [root_getElem?_eq 2025 (by unfold codeLen; omega)]; rfl
theorem dec_2026 : (image.code[2026]?).bind decodeInstruction = some (.base (.LD .x12 .x28 (1520 : BitVec 12))) := by rw [root_getElem?_eq 2026 (by unfold codeLen; omega)]; rfl
theorem dec_2027 : (image.code[2027]?).bind decodeInstruction = some (.base (.LD .x13 .x28 (1528 : BitVec 12))) := by rw [root_getElem?_eq 2027 (by unfold codeLen; omega)]; rfl
theorem dec_2028 : (image.code[2028]?).bind decodeInstruction = some (.base (.LD .x1 .x28 (1640 : BitVec 12))) := by rw [root_getElem?_eq 2028 (by unfold codeLen; omega)]; rfl
theorem dec_2029 : (image.code[2029]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2029 (by unfold codeLen; omega)]; rfl
theorem dec_2030 : (image.code[2030]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2030 (by unfold codeLen; omega)]; rfl
theorem dec_2031 : (image.code[2031]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2031 (by unfold codeLen; omega)]; rfl
theorem dec_2032 : (image.code[2032]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2032 (by unfold codeLen; omega)]; rfl
theorem dec_2033 : (image.code[2033]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2033 (by unfold codeLen; omega)]; rfl
theorem dec_2034 : (image.code[2034]?).bind decodeInstruction = some (.base (.LD .x1 .x28 (1640 : BitVec 12))) := by rw [root_getElem?_eq 2034 (by unfold codeLen; omega)]; rfl
theorem dec_2035 : (image.code[2035]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2035 (by unfold codeLen; omega)]; rfl
theorem dec_2036 : (image.code[2036]?).bind decodeInstruction = some (.base (.JAL .x30 (2096708 : BitVec 21))) := by rw [root_getElem?_eq 2036 (by unfold codeLen; omega)]; rfl
theorem dec_2037 : (image.code[2037]?).bind decodeInstruction = some (.base (.SD .x28 .x1 (1696 : BitVec 12))) := by rw [root_getElem?_eq 2037 (by unfold codeLen; omega)]; rfl
theorem dec_2038 : (image.code[2038]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 2038 (by unfold codeLen; omega)]; rfl
theorem dec_2039 : (image.code[2039]?).bind decodeInstruction = some (.base (.SLL .x6 .x5 .x10)) := by rw [root_getElem?_eq 2039 (by unfold codeLen; omega)]; rfl
theorem dec_2040 : (image.code[2040]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2040 (by unfold codeLen; omega)]; rfl
theorem dec_2041 : (image.code[2041]?).bind decodeInstruction = some (.base (.SD .x28 .x6 (1704 : BitVec 12))) := by rw [root_getElem?_eq 2041 (by unfold codeLen; omega)]; rfl
theorem dec_2042 : (image.code[2042]?).bind decodeInstruction = some (.base (.ADDI .x7 .x10 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2042 (by unfold codeLen; omega)]; rfl
theorem dec_2043 : (image.code[2043]?).bind decodeInstruction = some (.base (.SLL .x6 .x5 .x7)) := by rw [root_getElem?_eq 2043 (by unfold codeLen; omega)]; rfl
theorem dec_2044 : (image.code[2044]?).bind decodeInstruction = some (.base (.SD .x28 .x6 (1712 : BitVec 12))) := by rw [root_getElem?_eq 2044 (by unfold codeLen; omega)]; rfl
theorem dec_2045 : (image.code[2045]?).bind decodeInstruction = some (.base (.SD .x28 .x11 (1720 : BitVec 12))) := by rw [root_getElem?_eq 2045 (by unfold codeLen; omega)]; rfl
theorem dec_2046 : (image.code[2046]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (1728 : BitVec 12))) := by rw [root_getElem?_eq 2046 (by unfold codeLen; omega)]; rfl
theorem dec_2047 : (image.code[2047]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (1736 : BitVec 12))) := by rw [root_getElem?_eq 2047 (by unfold codeLen; omega)]; rfl
theorem dec_2048 : (image.code[2048]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (1744 : BitVec 12))) := by rw [root_getElem?_eq 2048 (by unfold codeLen; omega)]; rfl
theorem dec_2049 : (image.code[2049]?).bind decodeInstruction = some (.base (.JAL .x30 (2096656 : BitVec 21))) := by rw [root_getElem?_eq 2049 (by unfold codeLen; omega)]; rfl
theorem dec_2050 : (image.code[2050]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (1728 : BitVec 12))) := by rw [root_getElem?_eq 2050 (by unfold codeLen; omega)]; rfl
theorem dec_2051 : (image.code[2051]?).bind decodeInstruction = some (.base (.LD .x6 .x28 (1720 : BitVec 12))) := by rw [root_getElem?_eq 2051 (by unfold codeLen; omega)]; rfl
theorem dec_2052 : (image.code[2052]?).bind decodeInstruction = some (.base (.BGEU .x5 .x6 (336 : BitVec 13))) := by rw [root_getElem?_eq 2052 (by unfold codeLen; omega)]; rfl
theorem dec_2053 : (image.code[2053]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 2053 (by unfold codeLen; omega)]; rfl
theorem dec_2054 : (image.code[2054]?).bind decodeInstruction = some (.base .ECALL) := by rw [root_getElem?_eq 2054 (by unfold codeLen; omega)]; rfl
theorem dec_2055 : (image.code[2055]?).bind decodeInstruction = some (.base (.LD .x6 .x28 (1704 : BitVec 12))) := by rw [root_getElem?_eq 2055 (by unfold codeLen; omega)]; rfl
theorem dec_2056 : (image.code[2056]?).bind decodeInstruction = some (.base (.AND .x10 .x10 .x6)) := by rw [root_getElem?_eq 2056 (by unfold codeLen; omega)]; rfl
theorem dec_2057 : (image.code[2057]?).bind decodeInstruction = some (.base (.SD .x28 .x10 (1752 : BitVec 12))) := by rw [root_getElem?_eq 2057 (by unfold codeLen; omega)]; rfl
theorem dec_2058 : (image.code[2058]?).bind decodeInstruction = some (.base (.LD .x6 .x28 (1712 : BitVec 12))) := by rw [root_getElem?_eq 2058 (by unfold codeLen; omega)]; rfl
theorem dec_2059 : (image.code[2059]?).bind decodeInstruction = some (.base (.SUB .x5 .x10 .x6)) := by rw [root_getElem?_eq 2059 (by unfold codeLen; omega)]; rfl
theorem dec_2060 : (image.code[2060]?).bind decodeInstruction = some (.base (.LD .x7 .x28 (1656 : BitVec 12))) := by rw [root_getElem?_eq 2060 (by unfold codeLen; omega)]; rfl
theorem dec_2061 : (image.code[2061]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (44 : BitVec 13))) := by rw [root_getElem?_eq 2061 (by unfold codeLen; omega)]; rfl
theorem dec_2062 : (image.code[2062]?).bind decodeInstruction = some (.base (.BEQ .x5 .x0 (28 : BitVec 13))) := by rw [root_getElem?_eq 2062 (by unfold codeLen; omega)]; rfl
theorem dec_2063 : (image.code[2063]?).bind decodeInstruction = some (.base (.BEQ .x7 .x0 (16 : BitVec 13))) := by rw [root_getElem?_eq 2063 (by unfold codeLen; omega)]; rfl
theorem dec_2064 : (image.code[2064]?).bind decodeInstruction = some (.base (.SUB .x6 .x0 .x7)) := by rw [root_getElem?_eq 2064 (by unfold codeLen; omega)]; rfl
theorem dec_2065 : (image.code[2065]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2065 (by unfold codeLen; omega)]; rfl
theorem dec_2066 : (image.code[2066]?).bind decodeInstruction = some (.base (.JAL .x0 (32 : BitVec 21))) := by rw [root_getElem?_eq 2066 (by unfold codeLen; omega)]; rfl
theorem dec_2067 : (image.code[2067]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2067 (by unfold codeLen; omega)]; rfl
theorem dec_2068 : (image.code[2068]?).bind decodeInstruction = some (.base (.JAL .x0 (24 : BitVec 21))) := by rw [root_getElem?_eq 2068 (by unfold codeLen; omega)]; rfl
theorem dec_2069 : (image.code[2069]?).bind decodeInstruction = some (.base (.ADDI .x6 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 2069 (by unfold codeLen; omega)]; rfl
theorem dec_2070 : (image.code[2070]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2070 (by unfold codeLen; omega)]; rfl
theorem dec_2071 : (image.code[2071]?).bind decodeInstruction = some (.base (.JAL .x0 (12 : BitVec 21))) := by rw [root_getElem?_eq 2071 (by unfold codeLen; omega)]; rfl
theorem dec_2072 : (image.code[2072]?).bind decodeInstruction = some (.base (.SUB .x5 .x0 .x5)) := by rw [root_getElem?_eq 2072 (by unfold codeLen; omega)]; rfl
theorem dec_2073 : (image.code[2073]?).bind decodeInstruction = some (.base (.ADDI .x6 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 2073 (by unfold codeLen; omega)]; rfl
theorem dec_2074 : (image.code[2074]?).bind decodeInstruction = some (.base (.SD .x28 .x6 (1760 : BitVec 12))) := by rw [root_getElem?_eq 2074 (by unfold codeLen; omega)]; rfl
theorem dec_2075 : (image.code[2075]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (1768 : BitVec 12))) := by rw [root_getElem?_eq 2075 (by unfold codeLen; omega)]; rfl
theorem dec_2076 : (image.code[2076]?).bind decodeInstruction = some (.base (.ADDI .x10 .x28 (1776 : BitVec 12))) := by rw [root_getElem?_eq 2076 (by unfold codeLen; omega)]; rfl
theorem dec_2077 : (image.code[2077]?).bind decodeInstruction = some (.base (.ADDI .x11 .x28 (1760 : BitVec 12))) := by rw [root_getElem?_eq 2077 (by unfold codeLen; omega)]; rfl
theorem dec_2078 : (image.code[2078]?).bind decodeInstruction = some (.base (.ADDI .x12 .x28 (1760 : BitVec 12))) := by rw [root_getElem?_eq 2078 (by unfold codeLen; omega)]; rfl
theorem dec_2079 : (image.code[2079]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 2079 (by unfold codeLen; omega)]; rfl
theorem dec_2080 : (image.code[2080]?).bind decodeInstruction = some (.base (.ADDI .x14 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2080 (by unfold codeLen; omega)]; rfl
theorem dec_2081 : (image.code[2081]?).bind decodeInstruction = some (.base (.JAL .x1 (2089724 : BitVec 21))) := by rw [root_getElem?_eq 2081 (by unfold codeLen; omega)]; rfl
theorem dec_2082 : (image.code[2082]?).bind decodeInstruction = some (.base (.JAL .x30 (2096524 : BitVec 21))) := by rw [root_getElem?_eq 2082 (by unfold codeLen; omega)]; rfl
theorem dec_2083 : (image.code[2083]?).bind decodeInstruction = some (.base (.ADDI .x10 .x28 (1808 : BitVec 12))) := by rw [root_getElem?_eq 2083 (by unfold codeLen; omega)]; rfl
theorem dec_2084 : (image.code[2084]?).bind decodeInstruction = some (.base (.ADDI .x11 .x28 (1776 : BitVec 12))) := by rw [root_getElem?_eq 2084 (by unfold codeLen; omega)]; rfl
theorem dec_2085 : (image.code[2085]?).bind decodeInstruction = some (.base (.ADDI .x12 .x28 (1664 : BitVec 12))) := by rw [root_getElem?_eq 2085 (by unfold codeLen; omega)]; rfl
theorem dec_2086 : (image.code[2086]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 2086 (by unfold codeLen; omega)]; rfl
theorem dec_2087 : (image.code[2087]?).bind decodeInstruction = some (.base (.ADDI .x14 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2087 (by unfold codeLen; omega)]; rfl
theorem dec_2088 : (image.code[2088]?).bind decodeInstruction = some (.base (.JAL .x1 (2089696 : BitVec 21))) := by rw [root_getElem?_eq 2088 (by unfold codeLen; omega)]; rfl
theorem dec_2089 : (image.code[2089]?).bind decodeInstruction = some (.base (.JAL .x30 (2096496 : BitVec 21))) := by rw [root_getElem?_eq 2089 (by unfold codeLen; omega)]; rfl
theorem dec_2090 : (image.code[2090]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (1856 : BitVec 12))) := by rw [root_getElem?_eq 2090 (by unfold codeLen; omega)]; rfl
theorem dec_2091 : (image.code[2091]?).bind decodeInstruction = some (.base (.LD .x6 .x28 (1864 : BitVec 12))) := by rw [root_getElem?_eq 2091 (by unfold codeLen; omega)]; rfl
theorem dec_2092 : (image.code[2092]?).bind decodeInstruction = some (.base (.OR .x5 .x5 .x6)) := by rw [root_getElem?_eq 2092 (by unfold codeLen; omega)]; rfl
theorem dec_2093 : (image.code[2093]?).bind decodeInstruction = some (.base (.BNE .x5 .x0 (24 : BitVec 13))) := by rw [root_getElem?_eq 2093 (by unfold codeLen; omega)]; rfl
theorem dec_2094 : (image.code[2094]?).bind decodeInstruction = some (.base (.ADDI .x10 .x28 (1408 : BitVec 12))) := by rw [root_getElem?_eq 2094 (by unfold codeLen; omega)]; rfl
theorem dec_2095 : (image.code[2095]?).bind decodeInstruction = some (.base (.ADDI .x11 .x28 (1824 : BitVec 12))) := by rw [root_getElem?_eq 2095 (by unfold codeLen; omega)]; rfl
theorem dec_2096 : (image.code[2096]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 2096 (by unfold codeLen; omega)]; rfl
theorem dec_2097 : (image.code[2097]?).bind decodeInstruction = some (.base (.JAL .x1 (2089160 : BitVec 21))) := by rw [root_getElem?_eq 2097 (by unfold codeLen; omega)]; rfl
theorem dec_2098 : (image.code[2098]?).bind decodeInstruction = some (.base (.JAL .x0 (12 : BitVec 21))) := by rw [root_getElem?_eq 2098 (by unfold codeLen; omega)]; rfl
theorem dec_2099 : (image.code[2099]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (120 : BitVec 12))) := by rw [root_getElem?_eq 2099 (by unfold codeLen; omega)]; rfl
theorem dec_2100 : (image.code[2100]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (1432 : BitVec 12))) := by rw [root_getElem?_eq 2100 (by unfold codeLen; omega)]; rfl
theorem dec_2101 : (image.code[2101]?).bind decodeInstruction = some (.base (.JAL .x1 (2096488 : BitVec 21))) := by rw [root_getElem?_eq 2101 (by unfold codeLen; omega)]; rfl
theorem dec_2102 : (image.code[2102]?).bind decodeInstruction = some (.base (.JAL .x30 (2096444 : BitVec 21))) := by rw [root_getElem?_eq 2102 (by unfold codeLen; omega)]; rfl
theorem dec_2103 : (image.code[2103]?).bind decodeInstruction = some (.base (.SD .x28 .x10 (1872 : BitVec 12))) := by rw [root_getElem?_eq 2103 (by unfold codeLen; omega)]; rfl
theorem dec_2104 : (image.code[2104]?).bind decodeInstruction = some (.base (.SD .x28 .x11 (1880 : BitVec 12))) := by rw [root_getElem?_eq 2104 (by unfold codeLen; omega)]; rfl
theorem dec_2105 : (image.code[2105]?).bind decodeInstruction = some (.base (.SD .x28 .x12 (1888 : BitVec 12))) := by rw [root_getElem?_eq 2105 (by unfold codeLen; omega)]; rfl
theorem dec_2106 : (image.code[2106]?).bind decodeInstruction = some (.base (.SD .x28 .x13 (1896 : BitVec 12))) := by rw [root_getElem?_eq 2106 (by unfold codeLen; omega)]; rfl
theorem dec_2107 : (image.code[2107]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 2107 (by unfold codeLen; omega)]; rfl
theorem dec_2108 : (image.code[2108]?).bind decodeInstruction = some (.base .ECALL) := by rw [root_getElem?_eq 2108 (by unfold codeLen; omega)]; rfl
theorem dec_2109 : (image.code[2109]?).bind decodeInstruction = some (.base (.ADDI .x6 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 2109 (by unfold codeLen; omega)]; rfl
theorem dec_2110 : (image.code[2110]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 2110 (by unfold codeLen; omega)]; rfl
theorem dec_2111 : (image.code[2111]?).bind decodeInstruction = some (.base .ECALL) := by rw [root_getElem?_eq 2111 (by unfold codeLen; omega)]; rfl
theorem dec_2112 : (image.code[2112]?).bind decodeInstruction = some (.base (.ADDI .x7 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 2112 (by unfold codeLen; omega)]; rfl
theorem dec_2113 : (image.code[2113]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 2113 (by unfold codeLen; omega)]; rfl
theorem dec_2114 : (image.code[2114]?).bind decodeInstruction = some (.base .ECALL) := by rw [root_getElem?_eq 2114 (by unfold codeLen; omega)]; rfl
theorem dec_2115 : (image.code[2115]?).bind decodeInstruction = some (.base (.ADDI .x29 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 2115 (by unfold codeLen; omega)]; rfl
theorem dec_2116 : (image.code[2116]?).bind decodeInstruction = some (.base (.LD .x13 .x28 (1896 : BitVec 12))) := by rw [root_getElem?_eq 2116 (by unfold codeLen; omega)]; rfl
theorem dec_2117 : (image.code[2117]?).bind decodeInstruction = some (.base (.BNE .x13 .x0 (36 : BitVec 13))) := by rw [root_getElem?_eq 2117 (by unfold codeLen; omega)]; rfl
theorem dec_2118 : (image.code[2118]?).bind decodeInstruction = some (.base (.LD .x12 .x28 (1888 : BitVec 12))) := by rw [root_getElem?_eq 2118 (by unfold codeLen; omega)]; rfl
theorem dec_2119 : (image.code[2119]?).bind decodeInstruction = some (.base (.BLTU .x6 .x12 (28 : BitVec 13))) := by rw [root_getElem?_eq 2119 (by unfold codeLen; omega)]; rfl
theorem dec_2120 : (image.code[2120]?).bind decodeInstruction = some (.base (.BNE .x6 .x12 (48 : BitVec 13))) := by rw [root_getElem?_eq 2120 (by unfold codeLen; omega)]; rfl
theorem dec_2121 : (image.code[2121]?).bind decodeInstruction = some (.base (.LD .x11 .x28 (1880 : BitVec 12))) := by rw [root_getElem?_eq 2121 (by unfold codeLen; omega)]; rfl
theorem dec_2122 : (image.code[2122]?).bind decodeInstruction = some (.base (.BLTU .x7 .x11 (16 : BitVec 13))) := by rw [root_getElem?_eq 2122 (by unfold codeLen; omega)]; rfl
theorem dec_2123 : (image.code[2123]?).bind decodeInstruction = some (.base (.BNE .x7 .x11 (36 : BitVec 13))) := by rw [root_getElem?_eq 2123 (by unfold codeLen; omega)]; rfl
theorem dec_2124 : (image.code[2124]?).bind decodeInstruction = some (.base (.LD .x10 .x28 (1872 : BitVec 12))) := by rw [root_getElem?_eq 2124 (by unfold codeLen; omega)]; rfl
theorem dec_2125 : (image.code[2125]?).bind decodeInstruction = some (.base (.BGEU .x29 .x10 (28 : BitVec 13))) := by rw [root_getElem?_eq 2125 (by unfold codeLen; omega)]; rfl
theorem dec_2126 : (image.code[2126]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (1736 : BitVec 12))) := by rw [root_getElem?_eq 2126 (by unfold codeLen; omega)]; rfl
theorem dec_2127 : (image.code[2127]?).bind decodeInstruction = some (.base (.BNE .x5 .x0 (20 : BitVec 13))) := by rw [root_getElem?_eq 2127 (by unfold codeLen; omega)]; rfl
theorem dec_2128 : (image.code[2128]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 2128 (by unfold codeLen; omega)]; rfl
theorem dec_2129 : (image.code[2129]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (1736 : BitVec 12))) := by rw [root_getElem?_eq 2129 (by unfold codeLen; omega)]; rfl
theorem dec_2130 : (image.code[2130]?).bind decodeInstruction = some (.base (.LD .x6 .x28 (1752 : BitVec 12))) := by rw [root_getElem?_eq 2130 (by unfold codeLen; omega)]; rfl
theorem dec_2131 : (image.code[2131]?).bind decodeInstruction = some (.base (.SD .x28 .x6 (1744 : BitVec 12))) := by rw [root_getElem?_eq 2131 (by unfold codeLen; omega)]; rfl
theorem dec_2132 : (image.code[2132]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (1728 : BitVec 12))) := by rw [root_getElem?_eq 2132 (by unfold codeLen; omega)]; rfl
theorem dec_2133 : (image.code[2133]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2133 (by unfold codeLen; omega)]; rfl
theorem dec_2134 : (image.code[2134]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (1728 : BitVec 12))) := by rw [root_getElem?_eq 2134 (by unfold codeLen; omega)]; rfl
theorem dec_2135 : (image.code[2135]?).bind decodeInstruction = some (.base (.JAL .x0 (2096808 : BitVec 21))) := by rw [root_getElem?_eq 2135 (by unfold codeLen; omega)]; rfl
theorem dec_2136 : (image.code[2136]?).bind decodeInstruction = some (.base (.LD .x10 .x28 (1648 : BitVec 12))) := by rw [root_getElem?_eq 2136 (by unfold codeLen; omega)]; rfl
theorem dec_2137 : (image.code[2137]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (1736 : BitVec 12))) := by rw [root_getElem?_eq 2137 (by unfold codeLen; omega)]; rfl
theorem dec_2138 : (image.code[2138]?).bind decodeInstruction = some (.base (.BEQ .x5 .x0 (20 : BitVec 13))) := by rw [root_getElem?_eq 2138 (by unfold codeLen; omega)]; rfl
theorem dec_2139 : (image.code[2139]?).bind decodeInstruction = some (.base (.LD .x6 .x28 (1744 : BitVec 12))) := by rw [root_getElem?_eq 2139 (by unfold codeLen; omega)]; rfl
theorem dec_2140 : (image.code[2140]?).bind decodeInstruction = some (.base (.LD .x7 .x28 (1712 : BitVec 12))) := by rw [root_getElem?_eq 2140 (by unfold codeLen; omega)]; rfl
theorem dec_2141 : (image.code[2141]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)) := by rw [root_getElem?_eq 2141 (by unfold codeLen; omega)]; rfl
theorem dec_2142 : (image.code[2142]?).bind decodeInstruction = some (.base (.SUB .x10 .x10 .x7)) := by rw [root_getElem?_eq 2142 (by unfold codeLen; omega)]; rfl
theorem dec_2143 : (image.code[2143]?).bind decodeInstruction = some (.base (.LD .x1 .x28 (1696 : BitVec 12))) := by rw [root_getElem?_eq 2143 (by unfold codeLen; omega)]; rfl
theorem dec_2144 : (image.code[2144]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2144 (by unfold codeLen; omega)]; rfl
theorem dec_2145 : (image.code[2145]?).bind decodeInstruction = some (.base (.JAL .x30 (2096272 : BitVec 21))) := by rw [root_getElem?_eq 2145 (by unfold codeLen; omega)]; rfl
theorem dec_2146 : (image.code[2146]?).bind decodeInstruction = some (.base (.SD .x28 .x1 (8 : BitVec 12))) := by rw [root_getElem?_eq 2146 (by unfold codeLen; omega)]; rfl
theorem dec_2147 : (image.code[2147]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (64 : BitVec 12))) := by rw [root_getElem?_eq 2147 (by unfold codeLen; omega)]; rfl
theorem dec_2148 : (image.code[2148]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2148 (by unfold codeLen; omega)]; rfl
theorem dec_2149 : (image.code[2149]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (96 : BitVec 12))) := by rw [root_getElem?_eq 2149 (by unfold codeLen; omega)]; rfl
theorem dec_2150 : (image.code[2150]?).bind decodeInstruction = some (.base (.JAL .x30 (2096252 : BitVec 21))) := by rw [root_getElem?_eq 2150 (by unfold codeLen; omega)]; rfl
theorem dec_2151 : (image.code[2151]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (96 : BitVec 12))) := by rw [root_getElem?_eq 2151 (by unfold codeLen; omega)]; rfl
theorem dec_2152 : (image.code[2152]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (524 : BitVec 13))) := by rw [root_getElem?_eq 2152 (by unfold codeLen; omega)]; rfl
theorem dec_2153 : (image.code[2153]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2153 (by unfold codeLen; omega)]; rfl
theorem dec_2154 : (image.code[2154]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2064 : BitVec 12))) := by rw [root_getElem?_eq 2154 (by unfold codeLen; omega)]; rfl
theorem dec_2155 : (image.code[2155]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2155 (by unfold codeLen; omega)]; rfl
theorem dec_2156 : (image.code[2156]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2156 (by unfold codeLen; omega)]; rfl
theorem dec_2157 : (image.code[2157]?).bind decodeInstruction = some (.base (.JAL .x1 (2088888 : BitVec 21))) := by rw [root_getElem?_eq 2157 (by unfold codeLen; omega)]; rfl
theorem dec_2158 : (image.code[2158]?).bind decodeInstruction = some (.base (.JAL .x30 (2096220 : BitVec 21))) := by rw [root_getElem?_eq 2158 (by unfold codeLen; omega)]; rfl
theorem dec_2159 : (image.code[2159]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (96 : BitVec 12))) := by rw [root_getElem?_eq 2159 (by unfold codeLen; omega)]; rfl
theorem dec_2160 : (image.code[2160]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2160 (by unfold codeLen; omega)]; rfl
theorem dec_2161 : (image.code[2161]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (104 : BitVec 12))) := by rw [root_getElem?_eq 2161 (by unfold codeLen; omega)]; rfl
theorem dec_2162 : (image.code[2162]?).bind decodeInstruction = some (.base (.JAL .x30 (2096204 : BitVec 21))) := by rw [root_getElem?_eq 2162 (by unfold codeLen; omega)]; rfl
theorem dec_2163 : (image.code[2163]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (104 : BitVec 12))) := by rw [root_getElem?_eq 2163 (by unfold codeLen; omega)]; rfl
theorem dec_2164 : (image.code[2164]?).bind decodeInstruction = some (.base (.LD .x6 .x28 (64 : BitVec 12))) := by rw [root_getElem?_eq 2164 (by unfold codeLen; omega)]; rfl
theorem dec_2165 : (image.code[2165]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (252 : BitVec 13))) := by rw [root_getElem?_eq 2165 (by unfold codeLen; omega)]; rfl
theorem dec_2166 : (image.code[2166]?).bind decodeInstruction = some (.base (.LD .x7 .x28 (56 : BitVec 12))) := by rw [root_getElem?_eq 2166 (by unfold codeLen; omega)]; rfl
theorem dec_2167 : (image.code[2167]?).bind decodeInstruction = some (.base (.ADD .x6 .x7 .x5)) := by rw [root_getElem?_eq 2167 (by unfold codeLen; omega)]; rfl
theorem dec_2168 : (image.code[2168]?).bind decodeInstruction = some (.base (.ADDI .x29 .x6 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2168 (by unfold codeLen; omega)]; rfl
theorem dec_2169 : (image.code[2169]?).bind decodeInstruction = some (.base (.MUL .x30 .x6 .x29)) := by rw [root_getElem?_eq 2169 (by unfold codeLen; omega)]; rfl
theorem dec_2170 : (image.code[2170]?).bind decodeInstruction = some (.base (.SRLI .x30 .x30 (1 : BitVec 6))) := by rw [root_getElem?_eq 2170 (by unfold codeLen; omega)]; rfl
theorem dec_2171 : (image.code[2171]?).bind decodeInstruction = some (.base (.LD .x29 .x28 (96 : BitVec 12))) := by rw [root_getElem?_eq 2171 (by unfold codeLen; omega)]; rfl
theorem dec_2172 : (image.code[2172]?).bind decodeInstruction = some (.base (.ADD .x29 .x7 .x29)) := by rw [root_getElem?_eq 2172 (by unfold codeLen; omega)]; rfl
theorem dec_2173 : (image.code[2173]?).bind decodeInstruction = some (.base (.ADD .x30 .x30 .x29)) := by rw [root_getElem?_eq 2173 (by unfold codeLen; omega)]; rfl
theorem dec_2174 : (image.code[2174]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (56 : BitVec 12))) := by rw [root_getElem?_eq 2174 (by unfold codeLen; omega)]; rfl
theorem dec_2175 : (image.code[2175]?).bind decodeInstruction = some (.base (.MUL .x30 .x30 .x29)) := by rw [root_getElem?_eq 2175 (by unfold codeLen; omega)]; rfl
theorem dec_2176 : (image.code[2176]?).bind decodeInstruction = some (.base (.ADD .x11 .x26 .x30)) := by rw [root_getElem?_eq 2176 (by unfold codeLen; omega)]; rfl
theorem dec_2177 : (image.code[2177]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2177 (by unfold codeLen; omega)]; rfl
theorem dec_2178 : (image.code[2178]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2176 : BitVec 12))) := by rw [root_getElem?_eq 2178 (by unfold codeLen; omega)]; rfl
theorem dec_2179 : (image.code[2179]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2179 (by unfold codeLen; omega)]; rfl
theorem dec_2180 : (image.code[2180]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (7 : BitVec 12))) := by rw [root_getElem?_eq 2180 (by unfold codeLen; omega)]; rfl
theorem dec_2181 : (image.code[2181]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2181 (by unfold codeLen; omega)]; rfl
theorem dec_2182 : (image.code[2182]?).bind decodeInstruction = some (.base (.JAL .x1 (2091516 : BitVec 21))) := by rw [root_getElem?_eq 2182 (by unfold codeLen; omega)]; rfl
theorem dec_2183 : (image.code[2183]?).bind decodeInstruction = some (.base (.JAL .x30 (2096120 : BitVec 21))) := by rw [root_getElem?_eq 2183 (by unfold codeLen; omega)]; rfl
theorem dec_2184 : (image.code[2184]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (104 : BitVec 12))) := by rw [root_getElem?_eq 2184 (by unfold codeLen; omega)]; rfl
theorem dec_2185 : (image.code[2185]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 2185 (by unfold codeLen; omega)]; rfl
theorem dec_2186 : (image.code[2186]?).bind decodeInstruction = some (.base (.ADD .x5 .x28 .x5)) := by rw [root_getElem?_eq 2186 (by unfold codeLen; omega)]; rfl
theorem dec_2187 : (image.code[2187]?).bind decodeInstruction = some (.base (.LD .x12 .x5 (256 : BitVec 12))) := by rw [root_getElem?_eq 2187 (by unfold codeLen; omega)]; rfl
theorem dec_2188 : (image.code[2188]?).bind decodeInstruction = some (.base (.BGE .x12 .x0 (76 : BitVec 13))) := by rw [root_getElem?_eq 2188 (by unfold codeLen; omega)]; rfl
theorem dec_2189 : (image.code[2189]?).bind decodeInstruction = some (.base (.SUB .x12 .x0 .x12)) := by rw [root_getElem?_eq 2189 (by unfold codeLen; omega)]; rfl
theorem dec_2190 : (image.code[2190]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2190 (by unfold codeLen; omega)]; rfl
theorem dec_2191 : (image.code[2191]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2176 : BitVec 12))) := by rw [root_getElem?_eq 2191 (by unfold codeLen; omega)]; rfl
theorem dec_2192 : (image.code[2192]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2192 (by unfold codeLen; omega)]; rfl
theorem dec_2193 : (image.code[2193]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 2193 (by unfold codeLen; omega)]; rfl
theorem dec_2194 : (image.code[2194]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2194 (by unfold codeLen; omega)]; rfl
theorem dec_2195 : (image.code[2195]?).bind decodeInstruction = some (.base (.JAL .x1 (2091400 : BitVec 21))) := by rw [root_getElem?_eq 2195 (by unfold codeLen; omega)]; rfl
theorem dec_2196 : (image.code[2196]?).bind decodeInstruction = some (.base (.JAL .x30 (2096068 : BitVec 21))) := by rw [root_getElem?_eq 2196 (by unfold codeLen; omega)]; rfl
theorem dec_2197 : (image.code[2197]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2197 (by unfold codeLen; omega)]; rfl
theorem dec_2198 : (image.code[2198]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2064 : BitVec 12))) := by rw [root_getElem?_eq 2198 (by unfold codeLen; omega)]; rfl
theorem dec_2199 : (image.code[2199]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2199 (by unfold codeLen; omega)]; rfl
theorem dec_2200 : (image.code[2200]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 2200 (by unfold codeLen; omega)]; rfl
theorem dec_2201 : (image.code[2201]?).bind decodeInstruction = some (.base (.LUI .x12 (1 : BitVec 20))) := by rw [root_getElem?_eq 2201 (by unfold codeLen; omega)]; rfl
theorem dec_2202 : (image.code[2202]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (2176 : BitVec 12))) := by rw [root_getElem?_eq 2202 (by unfold codeLen; omega)]; rfl
theorem dec_2203 : (image.code[2203]?).bind decodeInstruction = some (.base (.ADD .x12 .x28 .x12)) := by rw [root_getElem?_eq 2203 (by unfold codeLen; omega)]; rfl
theorem dec_2204 : (image.code[2204]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2204 (by unfold codeLen; omega)]; rfl
theorem dec_2205 : (image.code[2205]?).bind decodeInstruction = some (.base (.JAL .x1 (2088864 : BitVec 21))) := by rw [root_getElem?_eq 2205 (by unfold codeLen; omega)]; rfl
theorem dec_2206 : (image.code[2206]?).bind decodeInstruction = some (.base (.JAL .x0 (68 : BitVec 21))) := by rw [root_getElem?_eq 2206 (by unfold codeLen; omega)]; rfl
theorem dec_2207 : (image.code[2207]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2207 (by unfold codeLen; omega)]; rfl
theorem dec_2208 : (image.code[2208]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2176 : BitVec 12))) := by rw [root_getElem?_eq 2208 (by unfold codeLen; omega)]; rfl
theorem dec_2209 : (image.code[2209]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2209 (by unfold codeLen; omega)]; rfl
theorem dec_2210 : (image.code[2210]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 2210 (by unfold codeLen; omega)]; rfl
theorem dec_2211 : (image.code[2211]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2211 (by unfold codeLen; omega)]; rfl
theorem dec_2212 : (image.code[2212]?).bind decodeInstruction = some (.base (.JAL .x1 (2091332 : BitVec 21))) := by rw [root_getElem?_eq 2212 (by unfold codeLen; omega)]; rfl
theorem dec_2213 : (image.code[2213]?).bind decodeInstruction = some (.base (.JAL .x30 (2096000 : BitVec 21))) := by rw [root_getElem?_eq 2213 (by unfold codeLen; omega)]; rfl
theorem dec_2214 : (image.code[2214]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2214 (by unfold codeLen; omega)]; rfl
theorem dec_2215 : (image.code[2215]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2064 : BitVec 12))) := by rw [root_getElem?_eq 2215 (by unfold codeLen; omega)]; rfl
theorem dec_2216 : (image.code[2216]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2216 (by unfold codeLen; omega)]; rfl
theorem dec_2217 : (image.code[2217]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 2217 (by unfold codeLen; omega)]; rfl
theorem dec_2218 : (image.code[2218]?).bind decodeInstruction = some (.base (.LUI .x12 (1 : BitVec 20))) := by rw [root_getElem?_eq 2218 (by unfold codeLen; omega)]; rfl
theorem dec_2219 : (image.code[2219]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (2176 : BitVec 12))) := by rw [root_getElem?_eq 2219 (by unfold codeLen; omega)]; rfl
theorem dec_2220 : (image.code[2220]?).bind decodeInstruction = some (.base (.ADD .x12 .x28 .x12)) := by rw [root_getElem?_eq 2220 (by unfold codeLen; omega)]; rfl
theorem dec_2221 : (image.code[2221]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2221 (by unfold codeLen; omega)]; rfl
theorem dec_2222 : (image.code[2222]?).bind decodeInstruction = some (.base (.JAL .x1 (2088868 : BitVec 21))) := by rw [root_getElem?_eq 2222 (by unfold codeLen; omega)]; rfl
theorem dec_2223 : (image.code[2223]?).bind decodeInstruction = some (.base (.JAL .x30 (2095960 : BitVec 21))) := by rw [root_getElem?_eq 2223 (by unfold codeLen; omega)]; rfl
theorem dec_2224 : (image.code[2224]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (104 : BitVec 12))) := by rw [root_getElem?_eq 2224 (by unfold codeLen; omega)]; rfl
theorem dec_2225 : (image.code[2225]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2225 (by unfold codeLen; omega)]; rfl
theorem dec_2226 : (image.code[2226]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (104 : BitVec 12))) := by rw [root_getElem?_eq 2226 (by unfold codeLen; omega)]; rfl
theorem dec_2227 : (image.code[2227]?).bind decodeInstruction = some (.base (.JAL .x0 (2096892 : BitVec 21))) := by rw [root_getElem?_eq 2227 (by unfold codeLen; omega)]; rfl
theorem dec_2228 : (image.code[2228]?).bind decodeInstruction = some (.base (.LUI .x5 (1 : BitVec 20))) := by rw [root_getElem?_eq 2228 (by unfold codeLen; omega)]; rfl
theorem dec_2229 : (image.code[2229]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (2064 : BitVec 12))) := by rw [root_getElem?_eq 2229 (by unfold codeLen; omega)]; rfl
theorem dec_2230 : (image.code[2230]?).bind decodeInstruction = some (.base (.ADD .x5 .x28 .x5)) := by rw [root_getElem?_eq 2230 (by unfold codeLen; omega)]; rfl
theorem dec_2231 : (image.code[2231]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 2231 (by unfold codeLen; omega)]; rfl
theorem dec_2232 : (image.code[2232]?).bind decodeInstruction = some (.base (.SD .x28 .x6 (1648 : BitVec 12))) := by rw [root_getElem?_eq 2232 (by unfold codeLen; omega)]; rfl
theorem dec_2233 : (image.code[2233]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2233 (by unfold codeLen; omega)]; rfl
theorem dec_2234 : (image.code[2234]?).bind decodeInstruction = some (.base (.SD .x28 .x6 (1656 : BitVec 12))) := by rw [root_getElem?_eq 2234 (by unfold codeLen; omega)]; rfl
theorem dec_2235 : (image.code[2235]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2235 (by unfold codeLen; omega)]; rfl
theorem dec_2236 : (image.code[2236]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2176 : BitVec 12))) := by rw [root_getElem?_eq 2236 (by unfold codeLen; omega)]; rfl
theorem dec_2237 : (image.code[2237]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2237 (by unfold codeLen; omega)]; rfl
theorem dec_2238 : (image.code[2238]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2238 (by unfold codeLen; omega)]; rfl
theorem dec_2239 : (image.code[2239]?).bind decodeInstruction = some (.base (.JAL .x1 (2088560 : BitVec 21))) := by rw [root_getElem?_eq 2239 (by unfold codeLen; omega)]; rfl
theorem dec_2240 : (image.code[2240]?).bind decodeInstruction = some (.base (.JAL .x30 (2095892 : BitVec 21))) := by rw [root_getElem?_eq 2240 (by unfold codeLen; omega)]; rfl
theorem dec_2241 : (image.code[2241]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2241 (by unfold codeLen; omega)]; rfl
theorem dec_2242 : (image.code[2242]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2176 : BitVec 12))) := by rw [root_getElem?_eq 2242 (by unfold codeLen; omega)]; rfl
theorem dec_2243 : (image.code[2243]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2243 (by unfold codeLen; omega)]; rfl
theorem dec_2244 : (image.code[2244]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (1920 : BitVec 12))) := by rw [root_getElem?_eq 2244 (by unfold codeLen; omega)]; rfl
theorem dec_2245 : (image.code[2245]?).bind decodeInstruction = some (.base (.ADD .x11 .x28 .x11)) := by rw [root_getElem?_eq 2245 (by unfold codeLen; omega)]; rfl
theorem dec_2246 : (image.code[2246]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 2246 (by unfold codeLen; omega)]; rfl
theorem dec_2247 : (image.code[2247]?).bind decodeInstruction = some (.base (.JAL .x1 (2088560 : BitVec 21))) := by rw [root_getElem?_eq 2247 (by unfold codeLen; omega)]; rfl
theorem dec_2248 : (image.code[2248]?).bind decodeInstruction = some (.base (.JAL .x30 (2095860 : BitVec 21))) := by rw [root_getElem?_eq 2248 (by unfold codeLen; omega)]; rfl
theorem dec_2249 : (image.code[2249]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (56 : BitVec 12))) := by rw [root_getElem?_eq 2249 (by unfold codeLen; omega)]; rfl
theorem dec_2250 : (image.code[2250]?).bind decodeInstruction = some (.base (.LD .x6 .x28 (96 : BitVec 12))) := by rw [root_getElem?_eq 2250 (by unfold codeLen; omega)]; rfl
theorem dec_2251 : (image.code[2251]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2251 (by unfold codeLen; omega)]; rfl
theorem dec_2252 : (image.code[2252]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (112 : BitVec 12))) := by rw [root_getElem?_eq 2252 (by unfold codeLen; omega)]; rfl
theorem dec_2253 : (image.code[2253]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x6)) := by rw [root_getElem?_eq 2253 (by unfold codeLen; omega)]; rfl
theorem dec_2254 : (image.code[2254]?).bind decodeInstruction = some (.base (.ADD .x11 .x23 .x5)) := by rw [root_getElem?_eq 2254 (by unfold codeLen; omega)]; rfl
theorem dec_2255 : (image.code[2255]?).bind decodeInstruction = some (.base (.LUI .x12 (1 : BitVec 20))) := by rw [root_getElem?_eq 2255 (by unfold codeLen; omega)]; rfl
theorem dec_2256 : (image.code[2256]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (2176 : BitVec 12))) := by rw [root_getElem?_eq 2256 (by unfold codeLen; omega)]; rfl
theorem dec_2257 : (image.code[2257]?).bind decodeInstruction = some (.base (.ADD .x12 .x28 .x12)) := by rw [root_getElem?_eq 2257 (by unfold codeLen; omega)]; rfl
theorem dec_2258 : (image.code[2258]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2258 (by unfold codeLen; omega)]; rfl
theorem dec_2259 : (image.code[2259]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2288 : BitVec 12))) := by rw [root_getElem?_eq 2259 (by unfold codeLen; omega)]; rfl
theorem dec_2260 : (image.code[2260]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2260 (by unfold codeLen; omega)]; rfl
theorem dec_2261 : (image.code[2261]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2261 (by unfold codeLen; omega)]; rfl
theorem dec_2262 : (image.code[2262]?).bind decodeInstruction = some (.base (.ADDI .x14 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2262 (by unfold codeLen; omega)]; rfl
theorem dec_2263 : (image.code[2263]?).bind decodeInstruction = some (.base (.JAL .x1 (2088996 : BitVec 21))) := by rw [root_getElem?_eq 2263 (by unfold codeLen; omega)]; rfl
theorem dec_2264 : (image.code[2264]?).bind decodeInstruction = some (.base (.JAL .x30 (2095796 : BitVec 21))) := by rw [root_getElem?_eq 2264 (by unfold codeLen; omega)]; rfl
theorem dec_2265 : (image.code[2265]?).bind decodeInstruction = some (.base (.ADDI .x10 .x28 (1664 : BitVec 12))) := by rw [root_getElem?_eq 2265 (by unfold codeLen; omega)]; rfl
theorem dec_2266 : (image.code[2266]?).bind decodeInstruction = some (.base (.LUI .x11 (1 : BitVec 20))) := by rw [root_getElem?_eq 2266 (by unfold codeLen; omega)]; rfl
theorem dec_2267 : (image.code[2267]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (2336 : BitVec 12))) := by rw [root_getElem?_eq 2267 (by unfold codeLen; omega)]; rfl
theorem dec_2268 : (image.code[2268]?).bind decodeInstruction = some (.base (.ADD .x11 .x28 .x11)) := by rw [root_getElem?_eq 2268 (by unfold codeLen; omega)]; rfl
theorem dec_2269 : (image.code[2269]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 2269 (by unfold codeLen; omega)]; rfl
theorem dec_2270 : (image.code[2270]?).bind decodeInstruction = some (.base (.JAL .x1 (2088468 : BitVec 21))) := by rw [root_getElem?_eq 2270 (by unfold codeLen; omega)]; rfl
theorem dec_2271 : (image.code[2271]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (17 : BitVec 12))) := by rw [root_getElem?_eq 2271 (by unfold codeLen; omega)]; rfl
theorem dec_2272 : (image.code[2272]?).bind decodeInstruction = some (.base (.LUI .x11 (512 : BitVec 20))) := by rw [root_getElem?_eq 2272 (by unfold codeLen; omega)]; rfl
theorem dec_2273 : (image.code[2273]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (1 : BitVec 12))) := by rw [root_getElem?_eq 2273 (by unfold codeLen; omega)]; rfl
theorem dec_2274 : (image.code[2274]?).bind decodeInstruction = some (.base (.JAL .x1 (2096200 : BitVec 21))) := by rw [root_getElem?_eq 2274 (by unfold codeLen; omega)]; rfl
theorem dec_2275 : (image.code[2275]?).bind decodeInstruction = some (.base (.JAL .x30 (2095752 : BitVec 21))) := by rw [root_getElem?_eq 2275 (by unfold codeLen; omega)]; rfl
theorem dec_2276 : (image.code[2276]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (96 : BitVec 12))) := by rw [root_getElem?_eq 2276 (by unfold codeLen; omega)]; rfl
theorem dec_2277 : (image.code[2277]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 2277 (by unfold codeLen; omega)]; rfl
theorem dec_2278 : (image.code[2278]?).bind decodeInstruction = some (.base (.ADD .x6 .x28 .x6)) := by rw [root_getElem?_eq 2278 (by unfold codeLen; omega)]; rfl
theorem dec_2279 : (image.code[2279]?).bind decodeInstruction = some (.base (.SD .x6 .x10 (256 : BitVec 12))) := by rw [root_getElem?_eq 2279 (by unfold codeLen; omega)]; rfl
theorem dec_2280 : (image.code[2280]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2280 (by unfold codeLen; omega)]; rfl
theorem dec_2281 : (image.code[2281]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (96 : BitVec 12))) := by rw [root_getElem?_eq 2281 (by unfold codeLen; omega)]; rfl
theorem dec_2282 : (image.code[2282]?).bind decodeInstruction = some (.base (.JAL .x0 (2096624 : BitVec 21))) := by rw [root_getElem?_eq 2282 (by unfold codeLen; omega)]; rfl
theorem dec_2283 : (image.code[2283]?).bind decodeInstruction = some (.base (.LD .x1 .x28 (8 : BitVec 12))) := by rw [root_getElem?_eq 2283 (by unfold codeLen; omega)]; rfl
theorem dec_2284 : (image.code[2284]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2284 (by unfold codeLen; omega)]; rfl
theorem dec_2285 : (image.code[2285]?).bind decodeInstruction = some (.base (.JAL .x30 (2095712 : BitVec 21))) := by rw [root_getElem?_eq 2285 (by unfold codeLen; omega)]; rfl
theorem dec_2286 : (image.code[2286]?).bind decodeInstruction = some (.base (.SD .x28 .x1 (8 : BitVec 12))) := by rw [root_getElem?_eq 2286 (by unfold codeLen; omega)]; rfl
theorem dec_2287 : (image.code[2287]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (1952 : BitVec 12))) := by rw [root_getElem?_eq 2287 (by unfold codeLen; omega)]; rfl
theorem dec_2288 : (image.code[2288]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2288 (by unfold codeLen; omega)]; rfl
theorem dec_2289 : (image.code[2289]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2289 (by unfold codeLen; omega)]; rfl
theorem dec_2290 : (image.code[2290]?).bind decodeInstruction = some (.base (.JAL .x1 (2088356 : BitVec 21))) := by rw [root_getElem?_eq 2290 (by unfold codeLen; omega)]; rfl
theorem dec_2291 : (image.code[2291]?).bind decodeInstruction = some (.base (.JAL .x30 (2095688 : BitVec 21))) := by rw [root_getElem?_eq 2291 (by unfold codeLen; omega)]; rfl
theorem dec_2292 : (image.code[2292]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (96 : BitVec 12))) := by rw [root_getElem?_eq 2292 (by unfold codeLen; omega)]; rfl
theorem dec_2293 : (image.code[2293]?).bind decodeInstruction = some (.base (.JAL .x30 (2095680 : BitVec 21))) := by rw [root_getElem?_eq 2293 (by unfold codeLen; omega)]; rfl
theorem dec_2294 : (image.code[2294]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (96 : BitVec 12))) := by rw [root_getElem?_eq 2294 (by unfold codeLen; omega)]; rfl
theorem dec_2295 : (image.code[2295]?).bind decodeInstruction = some (.base (.LD .x6 .x28 (64 : BitVec 12))) := by rw [root_getElem?_eq 2295 (by unfold codeLen; omega)]; rfl
theorem dec_2296 : (image.code[2296]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (548 : BitVec 13))) := by rw [root_getElem?_eq 2296 (by unfold codeLen; omega)]; rfl
theorem dec_2297 : (image.code[2297]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2297 (by unfold codeLen; omega)]; rfl
theorem dec_2298 : (image.code[2298]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2064 : BitVec 12))) := by rw [root_getElem?_eq 2298 (by unfold codeLen; omega)]; rfl
theorem dec_2299 : (image.code[2299]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2299 (by unfold codeLen; omega)]; rfl
theorem dec_2300 : (image.code[2300]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2300 (by unfold codeLen; omega)]; rfl
theorem dec_2301 : (image.code[2301]?).bind decodeInstruction = some (.base (.JAL .x1 (2088312 : BitVec 21))) := by rw [root_getElem?_eq 2301 (by unfold codeLen; omega)]; rfl
theorem dec_2302 : (image.code[2302]?).bind decodeInstruction = some (.base (.JAL .x30 (2095644 : BitVec 21))) := by rw [root_getElem?_eq 2302 (by unfold codeLen; omega)]; rfl
theorem dec_2303 : (image.code[2303]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (96 : BitVec 12))) := by rw [root_getElem?_eq 2303 (by unfold codeLen; omega)]; rfl
theorem dec_2304 : (image.code[2304]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 2304 (by unfold codeLen; omega)]; rfl
theorem dec_2305 : (image.code[2305]?).bind decodeInstruction = some (.base (.ADD .x6 .x28 .x6)) := by rw [root_getElem?_eq 2305 (by unfold codeLen; omega)]; rfl
theorem dec_2306 : (image.code[2306]?).bind decodeInstruction = some (.base (.LD .x11 .x6 (640 : BitVec 12))) := by rw [root_getElem?_eq 2306 (by unfold codeLen; omega)]; rfl
theorem dec_2307 : (image.code[2307]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2307 (by unfold codeLen; omega)]; rfl
theorem dec_2308 : (image.code[2308]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2112 : BitVec 12))) := by rw [root_getElem?_eq 2308 (by unfold codeLen; omega)]; rfl
theorem dec_2309 : (image.code[2309]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2309 (by unfold codeLen; omega)]; rfl
theorem dec_2310 : (image.code[2310]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (8 : BitVec 12))) := by rw [root_getElem?_eq 2310 (by unfold codeLen; omega)]; rfl
theorem dec_2311 : (image.code[2311]?).bind decodeInstruction = some (.base (.JAL .x1 (2088344 : BitVec 21))) := by rw [root_getElem?_eq 2311 (by unfold codeLen; omega)]; rfl
theorem dec_2312 : (image.code[2312]?).bind decodeInstruction = some (.base (.JAL .x30 (2095604 : BitVec 21))) := by rw [root_getElem?_eq 2312 (by unfold codeLen; omega)]; rfl
theorem dec_2313 : (image.code[2313]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (96 : BitVec 12))) := by rw [root_getElem?_eq 2313 (by unfold codeLen; omega)]; rfl
theorem dec_2314 : (image.code[2314]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2314 (by unfold codeLen; omega)]; rfl
theorem dec_2315 : (image.code[2315]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (104 : BitVec 12))) := by rw [root_getElem?_eq 2315 (by unfold codeLen; omega)]; rfl
theorem dec_2316 : (image.code[2316]?).bind decodeInstruction = some (.base (.JAL .x30 (2095588 : BitVec 21))) := by rw [root_getElem?_eq 2316 (by unfold codeLen; omega)]; rfl
theorem dec_2317 : (image.code[2317]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (104 : BitVec 12))) := by rw [root_getElem?_eq 2317 (by unfold codeLen; omega)]; rfl
theorem dec_2318 : (image.code[2318]?).bind decodeInstruction = some (.base (.LD .x6 .x28 (64 : BitVec 12))) := by rw [root_getElem?_eq 2318 (by unfold codeLen; omega)]; rfl
theorem dec_2319 : (image.code[2319]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (252 : BitVec 13))) := by rw [root_getElem?_eq 2319 (by unfold codeLen; omega)]; rfl
theorem dec_2320 : (image.code[2320]?).bind decodeInstruction = some (.base (.LD .x7 .x28 (56 : BitVec 12))) := by rw [root_getElem?_eq 2320 (by unfold codeLen; omega)]; rfl
theorem dec_2321 : (image.code[2321]?).bind decodeInstruction = some (.base (.ADD .x6 .x7 .x5)) := by rw [root_getElem?_eq 2321 (by unfold codeLen; omega)]; rfl
theorem dec_2322 : (image.code[2322]?).bind decodeInstruction = some (.base (.ADDI .x29 .x6 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2322 (by unfold codeLen; omega)]; rfl
theorem dec_2323 : (image.code[2323]?).bind decodeInstruction = some (.base (.MUL .x30 .x6 .x29)) := by rw [root_getElem?_eq 2323 (by unfold codeLen; omega)]; rfl
theorem dec_2324 : (image.code[2324]?).bind decodeInstruction = some (.base (.SRLI .x30 .x30 (1 : BitVec 6))) := by rw [root_getElem?_eq 2324 (by unfold codeLen; omega)]; rfl
theorem dec_2325 : (image.code[2325]?).bind decodeInstruction = some (.base (.LD .x29 .x28 (96 : BitVec 12))) := by rw [root_getElem?_eq 2325 (by unfold codeLen; omega)]; rfl
theorem dec_2326 : (image.code[2326]?).bind decodeInstruction = some (.base (.ADD .x29 .x7 .x29)) := by rw [root_getElem?_eq 2326 (by unfold codeLen; omega)]; rfl
theorem dec_2327 : (image.code[2327]?).bind decodeInstruction = some (.base (.ADD .x30 .x30 .x29)) := by rw [root_getElem?_eq 2327 (by unfold codeLen; omega)]; rfl
theorem dec_2328 : (image.code[2328]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (56 : BitVec 12))) := by rw [root_getElem?_eq 2328 (by unfold codeLen; omega)]; rfl
theorem dec_2329 : (image.code[2329]?).bind decodeInstruction = some (.base (.MUL .x30 .x30 .x29)) := by rw [root_getElem?_eq 2329 (by unfold codeLen; omega)]; rfl
theorem dec_2330 : (image.code[2330]?).bind decodeInstruction = some (.base (.ADD .x11 .x26 .x30)) := by rw [root_getElem?_eq 2330 (by unfold codeLen; omega)]; rfl
theorem dec_2331 : (image.code[2331]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2331 (by unfold codeLen; omega)]; rfl
theorem dec_2332 : (image.code[2332]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2176 : BitVec 12))) := by rw [root_getElem?_eq 2332 (by unfold codeLen; omega)]; rfl
theorem dec_2333 : (image.code[2333]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2333 (by unfold codeLen; omega)]; rfl
theorem dec_2334 : (image.code[2334]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (7 : BitVec 12))) := by rw [root_getElem?_eq 2334 (by unfold codeLen; omega)]; rfl
theorem dec_2335 : (image.code[2335]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2335 (by unfold codeLen; omega)]; rfl
theorem dec_2336 : (image.code[2336]?).bind decodeInstruction = some (.base (.JAL .x1 (2090900 : BitVec 21))) := by rw [root_getElem?_eq 2336 (by unfold codeLen; omega)]; rfl
theorem dec_2337 : (image.code[2337]?).bind decodeInstruction = some (.base (.JAL .x30 (2095504 : BitVec 21))) := by rw [root_getElem?_eq 2337 (by unfold codeLen; omega)]; rfl
theorem dec_2338 : (image.code[2338]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (104 : BitVec 12))) := by rw [root_getElem?_eq 2338 (by unfold codeLen; omega)]; rfl
theorem dec_2339 : (image.code[2339]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 2339 (by unfold codeLen; omega)]; rfl
theorem dec_2340 : (image.code[2340]?).bind decodeInstruction = some (.base (.ADD .x5 .x28 .x5)) := by rw [root_getElem?_eq 2340 (by unfold codeLen; omega)]; rfl
theorem dec_2341 : (image.code[2341]?).bind decodeInstruction = some (.base (.LD .x12 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2341 (by unfold codeLen; omega)]; rfl
theorem dec_2342 : (image.code[2342]?).bind decodeInstruction = some (.base (.BGE .x12 .x0 (76 : BitVec 13))) := by rw [root_getElem?_eq 2342 (by unfold codeLen; omega)]; rfl
theorem dec_2343 : (image.code[2343]?).bind decodeInstruction = some (.base (.SUB .x12 .x0 .x12)) := by rw [root_getElem?_eq 2343 (by unfold codeLen; omega)]; rfl
theorem dec_2344 : (image.code[2344]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2344 (by unfold codeLen; omega)]; rfl
theorem dec_2345 : (image.code[2345]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2176 : BitVec 12))) := by rw [root_getElem?_eq 2345 (by unfold codeLen; omega)]; rfl
theorem dec_2346 : (image.code[2346]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2346 (by unfold codeLen; omega)]; rfl
theorem dec_2347 : (image.code[2347]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 2347 (by unfold codeLen; omega)]; rfl
theorem dec_2348 : (image.code[2348]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2348 (by unfold codeLen; omega)]; rfl
theorem dec_2349 : (image.code[2349]?).bind decodeInstruction = some (.base (.JAL .x1 (2090784 : BitVec 21))) := by rw [root_getElem?_eq 2349 (by unfold codeLen; omega)]; rfl
theorem dec_2350 : (image.code[2350]?).bind decodeInstruction = some (.base (.JAL .x30 (2095452 : BitVec 21))) := by rw [root_getElem?_eq 2350 (by unfold codeLen; omega)]; rfl
theorem dec_2351 : (image.code[2351]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2351 (by unfold codeLen; omega)]; rfl
theorem dec_2352 : (image.code[2352]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2064 : BitVec 12))) := by rw [root_getElem?_eq 2352 (by unfold codeLen; omega)]; rfl
theorem dec_2353 : (image.code[2353]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2353 (by unfold codeLen; omega)]; rfl
theorem dec_2354 : (image.code[2354]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 2354 (by unfold codeLen; omega)]; rfl
theorem dec_2355 : (image.code[2355]?).bind decodeInstruction = some (.base (.LUI .x12 (1 : BitVec 20))) := by rw [root_getElem?_eq 2355 (by unfold codeLen; omega)]; rfl
theorem dec_2356 : (image.code[2356]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (2176 : BitVec 12))) := by rw [root_getElem?_eq 2356 (by unfold codeLen; omega)]; rfl
theorem dec_2357 : (image.code[2357]?).bind decodeInstruction = some (.base (.ADD .x12 .x28 .x12)) := by rw [root_getElem?_eq 2357 (by unfold codeLen; omega)]; rfl
theorem dec_2358 : (image.code[2358]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2358 (by unfold codeLen; omega)]; rfl
theorem dec_2359 : (image.code[2359]?).bind decodeInstruction = some (.base (.JAL .x1 (2088320 : BitVec 21))) := by rw [root_getElem?_eq 2359 (by unfold codeLen; omega)]; rfl
theorem dec_2360 : (image.code[2360]?).bind decodeInstruction = some (.base (.JAL .x0 (68 : BitVec 21))) := by rw [root_getElem?_eq 2360 (by unfold codeLen; omega)]; rfl
theorem dec_2361 : (image.code[2361]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2361 (by unfold codeLen; omega)]; rfl
theorem dec_2362 : (image.code[2362]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2176 : BitVec 12))) := by rw [root_getElem?_eq 2362 (by unfold codeLen; omega)]; rfl
theorem dec_2363 : (image.code[2363]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2363 (by unfold codeLen; omega)]; rfl
theorem dec_2364 : (image.code[2364]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 2364 (by unfold codeLen; omega)]; rfl
theorem dec_2365 : (image.code[2365]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2365 (by unfold codeLen; omega)]; rfl
theorem dec_2366 : (image.code[2366]?).bind decodeInstruction = some (.base (.JAL .x1 (2090716 : BitVec 21))) := by rw [root_getElem?_eq 2366 (by unfold codeLen; omega)]; rfl
theorem dec_2367 : (image.code[2367]?).bind decodeInstruction = some (.base (.JAL .x30 (2095384 : BitVec 21))) := by rw [root_getElem?_eq 2367 (by unfold codeLen; omega)]; rfl
theorem dec_2368 : (image.code[2368]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2368 (by unfold codeLen; omega)]; rfl
theorem dec_2369 : (image.code[2369]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2064 : BitVec 12))) := by rw [root_getElem?_eq 2369 (by unfold codeLen; omega)]; rfl
theorem dec_2370 : (image.code[2370]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2370 (by unfold codeLen; omega)]; rfl
theorem dec_2371 : (image.code[2371]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 2371 (by unfold codeLen; omega)]; rfl
theorem dec_2372 : (image.code[2372]?).bind decodeInstruction = some (.base (.LUI .x12 (1 : BitVec 20))) := by rw [root_getElem?_eq 2372 (by unfold codeLen; omega)]; rfl
theorem dec_2373 : (image.code[2373]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (2176 : BitVec 12))) := by rw [root_getElem?_eq 2373 (by unfold codeLen; omega)]; rfl
theorem dec_2374 : (image.code[2374]?).bind decodeInstruction = some (.base (.ADD .x12 .x28 .x12)) := by rw [root_getElem?_eq 2374 (by unfold codeLen; omega)]; rfl
theorem dec_2375 : (image.code[2375]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2375 (by unfold codeLen; omega)]; rfl
theorem dec_2376 : (image.code[2376]?).bind decodeInstruction = some (.base (.JAL .x1 (2088180 : BitVec 21))) := by rw [root_getElem?_eq 2376 (by unfold codeLen; omega)]; rfl
theorem dec_2377 : (image.code[2377]?).bind decodeInstruction = some (.base (.JAL .x30 (2095344 : BitVec 21))) := by rw [root_getElem?_eq 2377 (by unfold codeLen; omega)]; rfl
theorem dec_2378 : (image.code[2378]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (104 : BitVec 12))) := by rw [root_getElem?_eq 2378 (by unfold codeLen; omega)]; rfl
theorem dec_2379 : (image.code[2379]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2379 (by unfold codeLen; omega)]; rfl
theorem dec_2380 : (image.code[2380]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (104 : BitVec 12))) := by rw [root_getElem?_eq 2380 (by unfold codeLen; omega)]; rfl
theorem dec_2381 : (image.code[2381]?).bind decodeInstruction = some (.base (.JAL .x0 (2096892 : BitVec 21))) := by rw [root_getElem?_eq 2381 (by unfold codeLen; omega)]; rfl
theorem dec_2382 : (image.code[2382]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2382 (by unfold codeLen; omega)]; rfl
theorem dec_2383 : (image.code[2383]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2288 : BitVec 12))) := by rw [root_getElem?_eq 2383 (by unfold codeLen; omega)]; rfl
theorem dec_2384 : (image.code[2384]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2384 (by unfold codeLen; omega)]; rfl
theorem dec_2385 : (image.code[2385]?).bind decodeInstruction = some (.base (.LUI .x11 (1 : BitVec 20))) := by rw [root_getElem?_eq 2385 (by unfold codeLen; omega)]; rfl
theorem dec_2386 : (image.code[2386]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (2064 : BitVec 12))) := by rw [root_getElem?_eq 2386 (by unfold codeLen; omega)]; rfl
theorem dec_2387 : (image.code[2387]?).bind decodeInstruction = some (.base (.ADD .x11 .x28 .x11)) := by rw [root_getElem?_eq 2387 (by unfold codeLen; omega)]; rfl
theorem dec_2388 : (image.code[2388]?).bind decodeInstruction = some (.base (.ADDI .x12 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 2388 (by unfold codeLen; omega)]; rfl
theorem dec_2389 : (image.code[2389]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2389 (by unfold codeLen; omega)]; rfl
theorem dec_2390 : (image.code[2390]?).bind decodeInstruction = some (.base (.ADDI .x14 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2390 (by unfold codeLen; omega)]; rfl
theorem dec_2391 : (image.code[2391]?).bind decodeInstruction = some (.base (.ADDI .x15 .x9 (256 : BitVec 12))) := by rw [root_getElem?_eq 2391 (by unfold codeLen; omega)]; rfl
theorem dec_2392 : (image.code[2392]?).bind decodeInstruction = some (.base (.JAL .x1 (2088660 : BitVec 21))) := by rw [root_getElem?_eq 2392 (by unfold codeLen; omega)]; rfl
theorem dec_2393 : (image.code[2393]?).bind decodeInstruction = some (.base (.JAL .x30 (2095280 : BitVec 21))) := by rw [root_getElem?_eq 2393 (by unfold codeLen; omega)]; rfl
theorem dec_2394 : (image.code[2394]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2394 (by unfold codeLen; omega)]; rfl
theorem dec_2395 : (image.code[2395]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2176 : BitVec 12))) := by rw [root_getElem?_eq 2395 (by unfold codeLen; omega)]; rfl
theorem dec_2396 : (image.code[2396]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2396 (by unfold codeLen; omega)]; rfl
theorem dec_2397 : (image.code[2397]?).bind decodeInstruction = some (.base (.LUI .x11 (1 : BitVec 20))) := by rw [root_getElem?_eq 2397 (by unfold codeLen; omega)]; rfl
theorem dec_2398 : (image.code[2398]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (2336 : BitVec 12))) := by rw [root_getElem?_eq 2398 (by unfold codeLen; omega)]; rfl
theorem dec_2399 : (image.code[2399]?).bind decodeInstruction = some (.base (.ADD .x11 .x28 .x11)) := by rw [root_getElem?_eq 2399 (by unfold codeLen; omega)]; rfl
theorem dec_2400 : (image.code[2400]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2400 (by unfold codeLen; omega)]; rfl
theorem dec_2401 : (image.code[2401]?).bind decodeInstruction = some (.base (.JAL .x1 (2087944 : BitVec 21))) := by rw [root_getElem?_eq 2401 (by unfold codeLen; omega)]; rfl
theorem dec_2402 : (image.code[2402]?).bind decodeInstruction = some (.base (.JAL .x30 (2095244 : BitVec 21))) := by rw [root_getElem?_eq 2402 (by unfold codeLen; omega)]; rfl
theorem dec_2403 : (image.code[2403]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (56 : BitVec 12))) := by rw [root_getElem?_eq 2403 (by unfold codeLen; omega)]; rfl
theorem dec_2404 : (image.code[2404]?).bind decodeInstruction = some (.base (.LD .x6 .x28 (96 : BitVec 12))) := by rw [root_getElem?_eq 2404 (by unfold codeLen; omega)]; rfl
theorem dec_2405 : (image.code[2405]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2405 (by unfold codeLen; omega)]; rfl
theorem dec_2406 : (image.code[2406]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (112 : BitVec 12))) := by rw [root_getElem?_eq 2406 (by unfold codeLen; omega)]; rfl
theorem dec_2407 : (image.code[2407]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x6)) := by rw [root_getElem?_eq 2407 (by unfold codeLen; omega)]; rfl
theorem dec_2408 : (image.code[2408]?).bind decodeInstruction = some (.base (.ADD .x12 .x23 .x5)) := by rw [root_getElem?_eq 2408 (by unfold codeLen; omega)]; rfl
theorem dec_2409 : (image.code[2409]?).bind decodeInstruction = some (.base (.LUI .x11 (1 : BitVec 20))) := by rw [root_getElem?_eq 2409 (by unfold codeLen; omega)]; rfl
theorem dec_2410 : (image.code[2410]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (2176 : BitVec 12))) := by rw [root_getElem?_eq 2410 (by unfold codeLen; omega)]; rfl
theorem dec_2411 : (image.code[2411]?).bind decodeInstruction = some (.base (.ADD .x11 .x28 .x11)) := by rw [root_getElem?_eq 2411 (by unfold codeLen; omega)]; rfl
theorem dec_2412 : (image.code[2412]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2412 (by unfold codeLen; omega)]; rfl
theorem dec_2413 : (image.code[2413]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2288 : BitVec 12))) := by rw [root_getElem?_eq 2413 (by unfold codeLen; omega)]; rfl
theorem dec_2414 : (image.code[2414]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2414 (by unfold codeLen; omega)]; rfl
theorem dec_2415 : (image.code[2415]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2415 (by unfold codeLen; omega)]; rfl
theorem dec_2416 : (image.code[2416]?).bind decodeInstruction = some (.base (.ADDI .x14 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2416 (by unfold codeLen; omega)]; rfl
theorem dec_2417 : (image.code[2417]?).bind decodeInstruction = some (.base (.ADDI .x15 .x9 (256 : BitVec 12))) := by rw [root_getElem?_eq 2417 (by unfold codeLen; omega)]; rfl
theorem dec_2418 : (image.code[2418]?).bind decodeInstruction = some (.base (.JAL .x1 (2088556 : BitVec 21))) := by rw [root_getElem?_eq 2418 (by unfold codeLen; omega)]; rfl
theorem dec_2419 : (image.code[2419]?).bind decodeInstruction = some (.base (.JAL .x30 (2095176 : BitVec 21))) := by rw [root_getElem?_eq 2419 (by unfold codeLen; omega)]; rfl
theorem dec_2420 : (image.code[2420]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (1952 : BitVec 12))) := by rw [root_getElem?_eq 2420 (by unfold codeLen; omega)]; rfl
theorem dec_2421 : (image.code[2421]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2421 (by unfold codeLen; omega)]; rfl
theorem dec_2422 : (image.code[2422]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 2422 (by unfold codeLen; omega)]; rfl
theorem dec_2423 : (image.code[2423]?).bind decodeInstruction = some (.base (.LUI .x12 (1 : BitVec 20))) := by rw [root_getElem?_eq 2423 (by unfold codeLen; omega)]; rfl
theorem dec_2424 : (image.code[2424]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (2336 : BitVec 12))) := by rw [root_getElem?_eq 2424 (by unfold codeLen; omega)]; rfl
theorem dec_2425 : (image.code[2425]?).bind decodeInstruction = some (.base (.ADD .x12 .x28 .x12)) := by rw [root_getElem?_eq 2425 (by unfold codeLen; omega)]; rfl
theorem dec_2426 : (image.code[2426]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2426 (by unfold codeLen; omega)]; rfl
theorem dec_2427 : (image.code[2427]?).bind decodeInstruction = some (.base (.JAL .x1 (2087976 : BitVec 21))) := by rw [root_getElem?_eq 2427 (by unfold codeLen; omega)]; rfl
theorem dec_2428 : (image.code[2428]?).bind decodeInstruction = some (.base (.JAL .x30 (2095140 : BitVec 21))) := by rw [root_getElem?_eq 2428 (by unfold codeLen; omega)]; rfl
theorem dec_2429 : (image.code[2429]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (96 : BitVec 12))) := by rw [root_getElem?_eq 2429 (by unfold codeLen; omega)]; rfl
theorem dec_2430 : (image.code[2430]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2430 (by unfold codeLen; omega)]; rfl
theorem dec_2431 : (image.code[2431]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (96 : BitVec 12))) := by rw [root_getElem?_eq 2431 (by unfold codeLen; omega)]; rfl
theorem dec_2432 : (image.code[2432]?).bind decodeInstruction = some (.base (.JAL .x0 (2096596 : BitVec 21))) := by rw [root_getElem?_eq 2432 (by unfold codeLen; omega)]; rfl
theorem dec_2433 : (image.code[2433]?).bind decodeInstruction = some (.base (.LD .x1 .x28 (8 : BitVec 12))) := by rw [root_getElem?_eq 2433 (by unfold codeLen; omega)]; rfl
theorem dec_2434 : (image.code[2434]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2434 (by unfold codeLen; omega)]; rfl
theorem dec_2435 : (image.code[2435]?).bind decodeInstruction = some (.base (.JAL .x30 (2095112 : BitVec 21))) := by rw [root_getElem?_eq 2435 (by unfold codeLen; omega)]; rfl
theorem dec_2436 : (image.code[2436]?).bind decodeInstruction = some (.base (.SD .x28 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2436 (by unfold codeLen; omega)]; rfl
theorem dec_2437 : (image.code[2437]?).bind decodeInstruction = some (.base (.SD .x28 .x10 (56 : BitVec 12))) := by rw [root_getElem?_eq 2437 (by unfold codeLen; omega)]; rfl
theorem dec_2438 : (image.code[2438]?).bind decodeInstruction = some (.base (.SD .x28 .x11 (64 : BitVec 12))) := by rw [root_getElem?_eq 2438 (by unfold codeLen; omega)]; rfl
theorem dec_2439 : (image.code[2439]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (72 : BitVec 12))) := by rw [root_getElem?_eq 2439 (by unfold codeLen; omega)]; rfl
theorem dec_2440 : (image.code[2440]?).bind decodeInstruction = some (.base (.JAL .x30 (2095092 : BitVec 21))) := by rw [root_getElem?_eq 2440 (by unfold codeLen; omega)]; rfl
theorem dec_2441 : (image.code[2441]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (64 : BitVec 12))) := by rw [root_getElem?_eq 2441 (by unfold codeLen; omega)]; rfl
theorem dec_2442 : (image.code[2442]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 2442 (by unfold codeLen; omega)]; rfl
theorem dec_2443 : (image.code[2443]?).bind decodeInstruction = some (.base (.BLT .x5 .x6 (68 : BitVec 13))) := by rw [root_getElem?_eq 2443 (by unfold codeLen; omega)]; rfl
theorem dec_2444 : (image.code[2444]?).bind decodeInstruction = some (.base (.LD .x7 .x28 (56 : BitVec 12))) := by rw [root_getElem?_eq 2444 (by unfold codeLen; omega)]; rfl
theorem dec_2445 : (image.code[2445]?).bind decodeInstruction = some (.base (.ADD .x6 .x7 .x5)) := by rw [root_getElem?_eq 2445 (by unfold codeLen; omega)]; rfl
theorem dec_2446 : (image.code[2446]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2446 (by unfold codeLen; omega)]; rfl
theorem dec_2447 : (image.code[2447]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (112 : BitVec 12))) := by rw [root_getElem?_eq 2447 (by unfold codeLen; omega)]; rfl
theorem dec_2448 : (image.code[2448]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x29)) := by rw [root_getElem?_eq 2448 (by unfold codeLen; omega)]; rfl
theorem dec_2449 : (image.code[2449]?).bind decodeInstruction = some (.base (.ADD .x10 .x23 .x6)) := by rw [root_getElem?_eq 2449 (by unfold codeLen; omega)]; rfl
theorem dec_2450 : (image.code[2450]?).bind decodeInstruction = some (.base (.MUL .x7 .x7 .x29)) := by rw [root_getElem?_eq 2450 (by unfold codeLen; omega)]; rfl
theorem dec_2451 : (image.code[2451]?).bind decodeInstruction = some (.base (.ADD .x11 .x23 .x7)) := by rw [root_getElem?_eq 2451 (by unfold codeLen; omega)]; rfl
theorem dec_2452 : (image.code[2452]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2452 (by unfold codeLen; omega)]; rfl
theorem dec_2453 : (image.code[2453]?).bind decodeInstruction = some (.base (.JAL .x1 (2088064 : BitVec 21))) := by rw [root_getElem?_eq 2453 (by unfold codeLen; omega)]; rfl
theorem dec_2454 : (image.code[2454]?).bind decodeInstruction = some (.base (.BGE .x0 .x10 (24 : BitVec 13))) := by rw [root_getElem?_eq 2454 (by unfold codeLen; omega)]; rfl
theorem dec_2455 : (image.code[2455]?).bind decodeInstruction = some (.base (.JAL .x30 (2095032 : BitVec 21))) := by rw [root_getElem?_eq 2455 (by unfold codeLen; omega)]; rfl
theorem dec_2456 : (image.code[2456]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (64 : BitVec 12))) := by rw [root_getElem?_eq 2456 (by unfold codeLen; omega)]; rfl
theorem dec_2457 : (image.code[2457]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2457 (by unfold codeLen; omega)]; rfl
theorem dec_2458 : (image.code[2458]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 2458 (by unfold codeLen; omega)]; rfl
theorem dec_2459 : (image.code[2459]?).bind decodeInstruction = some (.base (.JAL .x0 (2097076 : BitVec 21))) := by rw [root_getElem?_eq 2459 (by unfold codeLen; omega)]; rfl
theorem dec_2460 : (image.code[2460]?).bind decodeInstruction = some (.base (.JAL .x30 (2095012 : BitVec 21))) := by rw [root_getElem?_eq 2460 (by unfold codeLen; omega)]; rfl
theorem dec_2461 : (image.code[2461]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (64 : BitVec 12))) := by rw [root_getElem?_eq 2461 (by unfold codeLen; omega)]; rfl
theorem dec_2462 : (image.code[2462]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 2462 (by unfold codeLen; omega)]; rfl
theorem dec_2463 : (image.code[2463]?).bind decodeInstruction = some (.base (.BLT .x5 .x6 (992 : BitVec 13))) := by rw [root_getElem?_eq 2463 (by unfold codeLen; omega)]; rfl
theorem dec_2464 : (image.code[2464]?).bind decodeInstruction = some (.base (.JAL .x30 (2093076 : BitVec 21))) := by rw [root_getElem?_eq 2464 (by unfold codeLen; omega)]; rfl
theorem dec_2465 : (image.code[2465]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (32 : BitVec 12))) := by rw [root_getElem?_eq 2465 (by unfold codeLen; omega)]; rfl
theorem dec_2466 : (image.code[2466]?).bind decodeInstruction = some (.base (.JAL .x30 (2094988 : BitVec 21))) := by rw [root_getElem?_eq 2466 (by unfold codeLen; omega)]; rfl
theorem dec_2467 : (image.code[2467]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (56 : BitVec 12))) := by rw [root_getElem?_eq 2467 (by unfold codeLen; omega)]; rfl
theorem dec_2468 : (image.code[2468]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (112 : BitVec 12))) := by rw [root_getElem?_eq 2468 (by unfold codeLen; omega)]; rfl
theorem dec_2469 : (image.code[2469]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x6)) := by rw [root_getElem?_eq 2469 (by unfold codeLen; omega)]; rfl
theorem dec_2470 : (image.code[2470]?).bind decodeInstruction = some (.base (.ADD .x11 .x23 .x5)) := by rw [root_getElem?_eq 2470 (by unfold codeLen; omega)]; rfl
theorem dec_2471 : (image.code[2471]?).bind decodeInstruction = some (.base (.ADDI .x10 .x28 (128 : BitVec 12))) := by rw [root_getElem?_eq 2471 (by unfold codeLen; omega)]; rfl
theorem dec_2472 : (image.code[2472]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2472 (by unfold codeLen; omega)]; rfl
theorem dec_2473 : (image.code[2473]?).bind decodeInstruction = some (.base (.JAL .x1 (2087656 : BitVec 21))) := by rw [root_getElem?_eq 2473 (by unfold codeLen; omega)]; rfl
theorem dec_2474 : (image.code[2474]?).bind decodeInstruction = some (.base (.JAL .x30 (2094956 : BitVec 21))) := by rw [root_getElem?_eq 2474 (by unfold codeLen; omega)]; rfl
theorem dec_2475 : (image.code[2475]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2475 (by unfold codeLen; omega)]; rfl
theorem dec_2476 : (image.code[2476]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2064 : BitVec 12))) := by rw [root_getElem?_eq 2476 (by unfold codeLen; omega)]; rfl
theorem dec_2477 : (image.code[2477]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2477 (by unfold codeLen; omega)]; rfl
theorem dec_2478 : (image.code[2478]?).bind decodeInstruction = some (.base (.ADDI .x11 .x28 (128 : BitVec 12))) := by rw [root_getElem?_eq 2478 (by unfold codeLen; omega)]; rfl
theorem dec_2479 : (image.code[2479]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2479 (by unfold codeLen; omega)]; rfl
theorem dec_2480 : (image.code[2480]?).bind decodeInstruction = some (.base (.JAL .x1 (2087628 : BitVec 21))) := by rw [root_getElem?_eq 2480 (by unfold codeLen; omega)]; rfl
theorem dec_2481 : (image.code[2481]?).bind decodeInstruction = some (.base (.JAL .x30 (2094928 : BitVec 21))) := by rw [root_getElem?_eq 2481 (by unfold codeLen; omega)]; rfl
theorem dec_2482 : (image.code[2482]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 2482 (by unfold codeLen; omega)]; rfl
theorem dec_2483 : (image.code[2483]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (96 : BitVec 12))) := by rw [root_getElem?_eq 2483 (by unfold codeLen; omega)]; rfl
theorem dec_2484 : (image.code[2484]?).bind decodeInstruction = some (.base (.JAL .x30 (2094916 : BitVec 21))) := by rw [root_getElem?_eq 2484 (by unfold codeLen; omega)]; rfl
theorem dec_2485 : (image.code[2485]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (96 : BitVec 12))) := by rw [root_getElem?_eq 2485 (by unfold codeLen; omega)]; rfl
theorem dec_2486 : (image.code[2486]?).bind decodeInstruction = some (.base (.LD .x6 .x28 (64 : BitVec 12))) := by rw [root_getElem?_eq 2486 (by unfold codeLen; omega)]; rfl
theorem dec_2487 : (image.code[2487]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (116 : BitVec 13))) := by rw [root_getElem?_eq 2487 (by unfold codeLen; omega)]; rfl
theorem dec_2488 : (image.code[2488]?).bind decodeInstruction = some (.base (.LD .x7 .x28 (56 : BitVec 12))) := by rw [root_getElem?_eq 2488 (by unfold codeLen; omega)]; rfl
theorem dec_2489 : (image.code[2489]?).bind decodeInstruction = some (.base (.ADD .x5 .x7 .x5)) := by rw [root_getElem?_eq 2489 (by unfold codeLen; omega)]; rfl
theorem dec_2490 : (image.code[2490]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (112 : BitVec 12))) := by rw [root_getElem?_eq 2490 (by unfold codeLen; omega)]; rfl
theorem dec_2491 : (image.code[2491]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x6)) := by rw [root_getElem?_eq 2491 (by unfold codeLen; omega)]; rfl
theorem dec_2492 : (image.code[2492]?).bind decodeInstruction = some (.base (.ADD .x10 .x23 .x5)) := by rw [root_getElem?_eq 2492 (by unfold codeLen; omega)]; rfl
theorem dec_2493 : (image.code[2493]?).bind decodeInstruction = some (.base (.LUI .x11 (1 : BitVec 20))) := by rw [root_getElem?_eq 2493 (by unfold codeLen; omega)]; rfl
theorem dec_2494 : (image.code[2494]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (2064 : BitVec 12))) := by rw [root_getElem?_eq 2494 (by unfold codeLen; omega)]; rfl
theorem dec_2495 : (image.code[2495]?).bind decodeInstruction = some (.base (.ADD .x11 .x28 .x11)) := by rw [root_getElem?_eq 2495 (by unfold codeLen; omega)]; rfl
theorem dec_2496 : (image.code[2496]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2496 (by unfold codeLen; omega)]; rfl
theorem dec_2497 : (image.code[2497]?).bind decodeInstruction = some (.base (.JAL .x1 (2087888 : BitVec 21))) := by rw [root_getElem?_eq 2497 (by unfold codeLen; omega)]; rfl
theorem dec_2498 : (image.code[2498]?).bind decodeInstruction = some (.base (.BGE .x0 .x10 (52 : BitVec 13))) := by rw [root_getElem?_eq 2498 (by unfold codeLen; omega)]; rfl
theorem dec_2499 : (image.code[2499]?).bind decodeInstruction = some (.base (.JAL .x30 (2094856 : BitVec 21))) := by rw [root_getElem?_eq 2499 (by unfold codeLen; omega)]; rfl
theorem dec_2500 : (image.code[2500]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (96 : BitVec 12))) := by rw [root_getElem?_eq 2500 (by unfold codeLen; omega)]; rfl
theorem dec_2501 : (image.code[2501]?).bind decodeInstruction = some (.base (.LD .x7 .x28 (56 : BitVec 12))) := by rw [root_getElem?_eq 2501 (by unfold codeLen; omega)]; rfl
theorem dec_2502 : (image.code[2502]?).bind decodeInstruction = some (.base (.ADD .x5 .x7 .x5)) := by rw [root_getElem?_eq 2502 (by unfold codeLen; omega)]; rfl
theorem dec_2503 : (image.code[2503]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (112 : BitVec 12))) := by rw [root_getElem?_eq 2503 (by unfold codeLen; omega)]; rfl
theorem dec_2504 : (image.code[2504]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x6)) := by rw [root_getElem?_eq 2504 (by unfold codeLen; omega)]; rfl
theorem dec_2505 : (image.code[2505]?).bind decodeInstruction = some (.base (.ADD .x11 .x23 .x5)) := by rw [root_getElem?_eq 2505 (by unfold codeLen; omega)]; rfl
theorem dec_2506 : (image.code[2506]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2506 (by unfold codeLen; omega)]; rfl
theorem dec_2507 : (image.code[2507]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2064 : BitVec 12))) := by rw [root_getElem?_eq 2507 (by unfold codeLen; omega)]; rfl
theorem dec_2508 : (image.code[2508]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2508 (by unfold codeLen; omega)]; rfl
theorem dec_2509 : (image.code[2509]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2509 (by unfold codeLen; omega)]; rfl
theorem dec_2510 : (image.code[2510]?).bind decodeInstruction = some (.base (.JAL .x1 (2087508 : BitVec 21))) := by rw [root_getElem?_eq 2510 (by unfold codeLen; omega)]; rfl
theorem dec_2511 : (image.code[2511]?).bind decodeInstruction = some (.base (.JAL .x30 (2094808 : BitVec 21))) := by rw [root_getElem?_eq 2511 (by unfold codeLen; omega)]; rfl
theorem dec_2512 : (image.code[2512]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (96 : BitVec 12))) := by rw [root_getElem?_eq 2512 (by unfold codeLen; omega)]; rfl
theorem dec_2513 : (image.code[2513]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2513 (by unfold codeLen; omega)]; rfl
theorem dec_2514 : (image.code[2514]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (96 : BitVec 12))) := by rw [root_getElem?_eq 2514 (by unfold codeLen; omega)]; rfl
theorem dec_2515 : (image.code[2515]?).bind decodeInstruction = some (.base (.JAL .x0 (2097028 : BitVec 21))) := by rw [root_getElem?_eq 2515 (by unfold codeLen; omega)]; rfl
theorem dec_2516 : (image.code[2516]?).bind decodeInstruction = some (.base (.JAL .x30 (2094788 : BitVec 21))) := by rw [root_getElem?_eq 2516 (by unfold codeLen; omega)]; rfl
theorem dec_2517 : (image.code[2517]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2517 (by unfold codeLen; omega)]; rfl
theorem dec_2518 : (image.code[2518]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2288 : BitVec 12))) := by rw [root_getElem?_eq 2518 (by unfold codeLen; omega)]; rfl
theorem dec_2519 : (image.code[2519]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2519 (by unfold codeLen; omega)]; rfl
theorem dec_2520 : (image.code[2520]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2520 (by unfold codeLen; omega)]; rfl
theorem dec_2521 : (image.code[2521]?).bind decodeInstruction = some (.base (.JAL .x1 (2087432 : BitVec 21))) := by rw [root_getElem?_eq 2521 (by unfold codeLen; omega)]; rfl
theorem dec_2522 : (image.code[2522]?).bind decodeInstruction = some (.base (.JAL .x30 (2094764 : BitVec 21))) := by rw [root_getElem?_eq 2522 (by unfold codeLen; omega)]; rfl
theorem dec_2523 : (image.code[2523]?).bind decodeInstruction = some (.base (.LUI .x5 (40669 : BitVec 20))) := by rw [root_getElem?_eq 2523 (by unfold codeLen; omega)]; rfl
theorem dec_2524 : (image.code[2524]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (488 : BitVec 12))) := by rw [root_getElem?_eq 2524 (by unfold codeLen; omega)]; rfl
theorem dec_2525 : (image.code[2525]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (32 : BitVec 6))) := by rw [root_getElem?_eq 2525 (by unfold codeLen; omega)]; rfl
theorem dec_2526 : (image.code[2526]?).bind decodeInstruction = some (.base (.LUI .x6 (421010 : BitVec 20))) := by rw [root_getElem?_eq 2526 (by unfold codeLen; omega)]; rfl
theorem dec_2527 : (image.code[2527]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (3968 : BitVec 12))) := by rw [root_getElem?_eq 2527 (by unfold codeLen; omega)]; rfl
theorem dec_2528 : (image.code[2528]?).bind decodeInstruction = some (.base (.SLLI .x6 .x6 (32 : BitVec 6))) := by rw [root_getElem?_eq 2528 (by unfold codeLen; omega)]; rfl
theorem dec_2529 : (image.code[2529]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (32 : BitVec 6))) := by rw [root_getElem?_eq 2529 (by unfold codeLen; omega)]; rfl
theorem dec_2530 : (image.code[2530]?).bind decodeInstruction = some (.base (.OR .x5 .x5 .x6)) := by rw [root_getElem?_eq 2530 (by unfold codeLen; omega)]; rfl
theorem dec_2531 : (image.code[2531]?).bind decodeInstruction = some (.base (.LUI .x7 (1 : BitVec 20))) := by rw [root_getElem?_eq 2531 (by unfold codeLen; omega)]; rfl
theorem dec_2532 : (image.code[2532]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (2352 : BitVec 12))) := by rw [root_getElem?_eq 2532 (by unfold codeLen; omega)]; rfl
theorem dec_2533 : (image.code[2533]?).bind decodeInstruction = some (.base (.ADD .x7 .x28 .x7)) := by rw [root_getElem?_eq 2533 (by unfold codeLen; omega)]; rfl
theorem dec_2534 : (image.code[2534]?).bind decodeInstruction = some (.base (.SD .x7 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 2534 (by unfold codeLen; omega)]; rfl
theorem dec_2535 : (image.code[2535]?).bind decodeInstruction = some (.base (.LUI .x10 (1 : BitVec 20))) := by rw [root_getElem?_eq 2535 (by unfold codeLen; omega)]; rfl
theorem dec_2536 : (image.code[2536]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (2176 : BitVec 12))) := by rw [root_getElem?_eq 2536 (by unfold codeLen; omega)]; rfl
theorem dec_2537 : (image.code[2537]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2537 (by unfold codeLen; omega)]; rfl
theorem dec_2538 : (image.code[2538]?).bind decodeInstruction = some (.base (.LUI .x11 (1 : BitVec 20))) := by rw [root_getElem?_eq 2538 (by unfold codeLen; omega)]; rfl
theorem dec_2539 : (image.code[2539]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (2368 : BitVec 12))) := by rw [root_getElem?_eq 2539 (by unfold codeLen; omega)]; rfl
theorem dec_2540 : (image.code[2540]?).bind decodeInstruction = some (.base (.ADD .x11 .x28 .x11)) := by rw [root_getElem?_eq 2540 (by unfold codeLen; omega)]; rfl
theorem dec_2541 : (image.code[2541]?).bind decodeInstruction = some (.base (.LUI .x12 (1 : BitVec 20))) := by rw [root_getElem?_eq 2541 (by unfold codeLen; omega)]; rfl
theorem dec_2542 : (image.code[2542]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (2288 : BitVec 12))) := by rw [root_getElem?_eq 2542 (by unfold codeLen; omega)]; rfl
theorem dec_2543 : (image.code[2543]?).bind decodeInstruction = some (.base (.ADD .x12 .x28 .x12)) := by rw [root_getElem?_eq 2543 (by unfold codeLen; omega)]; rfl
theorem dec_2544 : (image.code[2544]?).bind decodeInstruction = some (.base (.LUI .x13 (1 : BitVec 20))) := by rw [root_getElem?_eq 2544 (by unfold codeLen; omega)]; rfl
theorem dec_2545 : (image.code[2545]?).bind decodeInstruction = some (.base (.ADDI .x13 .x13 (2064 : BitVec 12))) := by rw [root_getElem?_eq 2545 (by unfold codeLen; omega)]; rfl
theorem dec_2546 : (image.code[2546]?).bind decodeInstruction = some (.base (.ADD .x13 .x28 .x13)) := by rw [root_getElem?_eq 2546 (by unfold codeLen; omega)]; rfl
theorem dec_2547 : (image.code[2547]?).bind decodeInstruction = some (.base (.ADDI .x14 .x0 (10 : BitVec 12))) := by rw [root_getElem?_eq 2547 (by unfold codeLen; omega)]; rfl
theorem dec_2548 : (image.code[2548]?).bind decodeInstruction = some (.base (.ADDI .x15 .x0 (10 : BitVec 12))) := by rw [root_getElem?_eq 2548 (by unfold codeLen; omega)]; rfl
theorem dec_2549 : (image.code[2549]?).bind decodeInstruction = some (.base (.ADDI .x16 .x21 (0 : BitVec 12))) := by rw [root_getElem?_eq 2549 (by unfold codeLen; omega)]; rfl
theorem dec_2550 : (image.code[2550]?).bind decodeInstruction = some (.base (.JAL .x1 (2088300 : BitVec 21))) := by rw [root_getElem?_eq 2550 (by unfold codeLen; omega)]; rfl
theorem dec_2551 : (image.code[2551]?).bind decodeInstruction = some (.base (.JAL .x30 (2094648 : BitVec 21))) := by rw [root_getElem?_eq 2551 (by unfold codeLen; omega)]; rfl
theorem dec_2552 : (image.code[2552]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (1920 : BitVec 12))) := by rw [root_getElem?_eq 2552 (by unfold codeLen; omega)]; rfl
theorem dec_2553 : (image.code[2553]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2553 (by unfold codeLen; omega)]; rfl
theorem dec_2554 : (image.code[2554]?).bind decodeInstruction = some (.base (.LUI .x11 (1 : BitVec 20))) := by rw [root_getElem?_eq 2554 (by unfold codeLen; omega)]; rfl
theorem dec_2555 : (image.code[2555]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (2176 : BitVec 12))) := by rw [root_getElem?_eq 2555 (by unfold codeLen; omega)]; rfl
theorem dec_2556 : (image.code[2556]?).bind decodeInstruction = some (.base (.ADD .x11 .x28 .x11)) := by rw [root_getElem?_eq 2556 (by unfold codeLen; omega)]; rfl
theorem dec_2557 : (image.code[2557]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 2557 (by unfold codeLen; omega)]; rfl
theorem dec_2558 : (image.code[2558]?).bind decodeInstruction = some (.base (.JAL .x1 (2087316 : BitVec 21))) := by rw [root_getElem?_eq 2558 (by unfold codeLen; omega)]; rfl
theorem dec_2559 : (image.code[2559]?).bind decodeInstruction = some (.base (.JAL .x30 (2094616 : BitVec 21))) := by rw [root_getElem?_eq 2559 (by unfold codeLen; omega)]; rfl
theorem dec_2560 : (image.code[2560]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (24 : BitVec 12))) := by rw [root_getElem?_eq 2560 (by unfold codeLen; omega)]; rfl
theorem dec_2561 : (image.code[2561]?).bind decodeInstruction = some (.base (.JAL .x30 (2094608 : BitVec 21))) := by rw [root_getElem?_eq 2561 (by unfold codeLen; omega)]; rfl
theorem dec_2562 : (image.code[2562]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (24 : BitVec 12))) := by rw [root_getElem?_eq 2562 (by unfold codeLen; omega)]; rfl
theorem dec_2563 : (image.code[2563]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 2563 (by unfold codeLen; omega)]; rfl
theorem dec_2564 : (image.code[2564]?).bind decodeInstruction = some (.base (.BGEU .x5 .x6 (588 : BitVec 13))) := by rw [root_getElem?_eq 2564 (by unfold codeLen; omega)]; rfl
theorem dec_2565 : (image.code[2565]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (16 : BitVec 12))) := by rw [root_getElem?_eq 2565 (by unfold codeLen; omega)]; rfl
theorem dec_2566 : (image.code[2566]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2566 (by unfold codeLen; omega)]; rfl
theorem dec_2567 : (image.code[2567]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (16 : BitVec 12))) := by rw [root_getElem?_eq 2567 (by unfold codeLen; omega)]; rfl
theorem dec_2568 : (image.code[2568]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (32 : BitVec 12))) := by rw [root_getElem?_eq 2568 (by unfold codeLen; omega)]; rfl
theorem dec_2569 : (image.code[2569]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (40 : BitVec 12))) := by rw [root_getElem?_eq 2569 (by unfold codeLen; omega)]; rfl
theorem dec_2570 : (image.code[2570]?).bind decodeInstruction = some (.base (.JAL .x30 (2094572 : BitVec 21))) := by rw [root_getElem?_eq 2570 (by unfold codeLen; omega)]; rfl
theorem dec_2571 : (image.code[2571]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (40 : BitVec 12))) := by rw [root_getElem?_eq 2571 (by unfold codeLen; omega)]; rfl
theorem dec_2572 : (image.code[2572]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 2572 (by unfold codeLen; omega)]; rfl
theorem dec_2573 : (image.code[2573]?).bind decodeInstruction = some (.base (.SLLI .x6 .x6 (50 : BitVec 6))) := by rw [root_getElem?_eq 2573 (by unfold codeLen; omega)]; rfl
theorem dec_2574 : (image.code[2574]?).bind decodeInstruction = some (.base (.BLTU .x5 .x6 (20 : BitVec 13))) := by rw [root_getElem?_eq 2574 (by unfold codeLen; omega)]; rfl
theorem dec_2575 : (image.code[2575]?).bind decodeInstruction = some (.base (.BNE .x5 .x6 (412 : BitVec 13))) := by rw [root_getElem?_eq 2575 (by unfold codeLen; omega)]; rfl
theorem dec_2576 : (image.code[2576]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (32 : BitVec 12))) := by rw [root_getElem?_eq 2576 (by unfold codeLen; omega)]; rfl
theorem dec_2577 : (image.code[2577]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2577 (by unfold codeLen; omega)]; rfl
theorem dec_2578 : (image.code[2578]?).bind decodeInstruction = some (.base (.BGEU .x5 .x6 (400 : BitVec 13))) := by rw [root_getElem?_eq 2578 (by unfold codeLen; omega)]; rfl
theorem dec_2579 : (image.code[2579]?).bind decodeInstruction = some (.base (.JAL .x1 (2095416 : BitVec 21))) := by rw [root_getElem?_eq 2579 (by unfold codeLen; omega)]; rfl
theorem dec_2580 : (image.code[2580]?).bind decodeInstruction = some (.base (.JAL .x30 (2094532 : BitVec 21))) := by rw [root_getElem?_eq 2580 (by unfold codeLen; omega)]; rfl
theorem dec_2581 : (image.code[2581]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (48 : BitVec 12))) := by rw [root_getElem?_eq 2581 (by unfold codeLen; omega)]; rfl
theorem dec_2582 : (image.code[2582]?).bind decodeInstruction = some (.base (.JAL .x30 (2094524 : BitVec 21))) := by rw [root_getElem?_eq 2582 (by unfold codeLen; omega)]; rfl
theorem dec_2583 : (image.code[2583]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (48 : BitVec 12))) := by rw [root_getElem?_eq 2583 (by unfold codeLen; omega)]; rfl
theorem dec_2584 : (image.code[2584]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (28 : BitVec 12))) := by rw [root_getElem?_eq 2584 (by unfold codeLen; omega)]; rfl
theorem dec_2585 : (image.code[2585]?).bind decodeInstruction = some (.base (.BGEU .x5 .x6 (336 : BitVec 13))) := by rw [root_getElem?_eq 2585 (by unfold codeLen; omega)]; rfl
theorem dec_2586 : (image.code[2586]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2586 (by unfold codeLen; omega)]; rfl
theorem dec_2587 : (image.code[2587]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2587 (by unfold codeLen; omega)]; rfl
theorem dec_2588 : (image.code[2588]?).bind decodeInstruction = some (.base (.LD .x29 .x28 (64 : BitVec 12))) := by rw [root_getElem?_eq 2588 (by unfold codeLen; omega)]; rfl
theorem dec_2589 : (image.code[2589]?).bind decodeInstruction = some (.base (.BGE .x7 .x29 (36 : BitVec 13))) := by rw [root_getElem?_eq 2589 (by unfold codeLen; omega)]; rfl
theorem dec_2590 : (image.code[2590]?).bind decodeInstruction = some (.base (.SLLI .x30 .x7 (3 : BitVec 6))) := by rw [root_getElem?_eq 2590 (by unfold codeLen; omega)]; rfl
theorem dec_2591 : (image.code[2591]?).bind decodeInstruction = some (.base (.ADD .x30 .x28 .x30)) := by rw [root_getElem?_eq 2591 (by unfold codeLen; omega)]; rfl
theorem dec_2592 : (image.code[2592]?).bind decodeInstruction = some (.base (.LD .x31 .x30 (256 : BitVec 12))) := by rw [root_getElem?_eq 2592 (by unfold codeLen; omega)]; rfl
theorem dec_2593 : (image.code[2593]?).bind decodeInstruction = some (.base (.ANDI .x31 .x31 (1 : BitVec 12))) := by rw [root_getElem?_eq 2593 (by unfold codeLen; omega)]; rfl
theorem dec_2594 : (image.code[2594]?).bind decodeInstruction = some (.base (.SLL .x31 .x31 .x7)) := by rw [root_getElem?_eq 2594 (by unfold codeLen; omega)]; rfl
theorem dec_2595 : (image.code[2595]?).bind decodeInstruction = some (.base (.OR .x6 .x6 .x31)) := by rw [root_getElem?_eq 2595 (by unfold codeLen; omega)]; rfl
theorem dec_2596 : (image.code[2596]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (1 : BitVec 12))) := by rw [root_getElem?_eq 2596 (by unfold codeLen; omega)]; rfl
theorem dec_2597 : (image.code[2597]?).bind decodeInstruction = some (.base (.JAL .x0 (2097120 : BitVec 21))) := by rw [root_getElem?_eq 2597 (by unfold codeLen; omega)]; rfl
theorem dec_2598 : (image.code[2598]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (48 : BitVec 12))) := by rw [root_getElem?_eq 2598 (by unfold codeLen; omega)]; rfl
theorem dec_2599 : (image.code[2599]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (44 : BitVec 6))) := by rw [root_getElem?_eq 2599 (by unfold codeLen; omega)]; rfl
theorem dec_2600 : (image.code[2600]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2600 (by unfold codeLen; omega)]; rfl
theorem dec_2601 : (image.code[2601]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (360 : BitVec 12))) := by rw [root_getElem?_eq 2601 (by unfold codeLen; omega)]; rfl
theorem dec_2602 : (image.code[2602]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x7)) := by rw [root_getElem?_eq 2602 (by unfold codeLen; omega)]; rfl
theorem dec_2603 : (image.code[2603]?).bind decodeInstruction = some (.base (.LUI .x7 (1 : BitVec 20))) := by rw [root_getElem?_eq 2603 (by unfold codeLen; omega)]; rfl
theorem dec_2604 : (image.code[2604]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x7)) := by rw [root_getElem?_eq 2604 (by unfold codeLen; omega)]; rfl
theorem dec_2605 : (image.code[2605]?).bind decodeInstruction = some (.base (.ADD .x5 .x28 .x5)) := by rw [root_getElem?_eq 2605 (by unfold codeLen; omega)]; rfl
theorem dec_2606 : (image.code[2606]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (112 : BitVec 12))) := by rw [root_getElem?_eq 2606 (by unfold codeLen; omega)]; rfl
theorem dec_2607 : (image.code[2607]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 2607 (by unfold codeLen; omega)]; rfl
theorem dec_2608 : (image.code[2608]?).bind decodeInstruction = some (.base (.LD .x7 .x28 (16 : BitVec 12))) := by rw [root_getElem?_eq 2608 (by unfold codeLen; omega)]; rfl
theorem dec_2609 : (image.code[2609]?).bind decodeInstruction = some (.base (.BEQ .x6 .x7 (28 : BitVec 13))) := by rw [root_getElem?_eq 2609 (by unfold codeLen; omega)]; rfl
theorem dec_2610 : (image.code[2610]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 2610 (by unfold codeLen; omega)]; rfl
theorem dec_2611 : (image.code[2611]?).bind decodeInstruction = some (.base (.ADDI .x10 .x5 (8 : BitVec 12))) := by rw [root_getElem?_eq 2611 (by unfold codeLen; omega)]; rfl
theorem dec_2612 : (image.code[2612]?).bind decodeInstruction = some (.base (.ADDI .x11 .x28 (256 : BitVec 12))) := by rw [root_getElem?_eq 2612 (by unfold codeLen; omega)]; rfl
theorem dec_2613 : (image.code[2613]?).bind decodeInstruction = some (.base (.LD .x12 .x28 (64 : BitVec 12))) := by rw [root_getElem?_eq 2613 (by unfold codeLen; omega)]; rfl
theorem dec_2614 : (image.code[2614]?).bind decodeInstruction = some (.base (.JAL .x1 (2087092 : BitVec 21))) := by rw [root_getElem?_eq 2614 (by unfold codeLen; omega)]; rfl
theorem dec_2615 : (image.code[2615]?).bind decodeInstruction = some (.base (.JAL .x0 (216 : BitVec 21))) := by rw [root_getElem?_eq 2615 (by unfold codeLen; omega)]; rfl
theorem dec_2616 : (image.code[2616]?).bind decodeInstruction = some (.base (.SD .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2616 (by unfold codeLen; omega)]; rfl
theorem dec_2617 : (image.code[2617]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2617 (by unfold codeLen; omega)]; rfl
theorem dec_2618 : (image.code[2618]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2618 (by unfold codeLen; omega)]; rfl
theorem dec_2619 : (image.code[2619]?).bind decodeInstruction = some (.base (.LD .x29 .x28 (64 : BitVec 12))) := by rw [root_getElem?_eq 2619 (by unfold codeLen; omega)]; rfl
theorem dec_2620 : (image.code[2620]?).bind decodeInstruction = some (.base (.BGE .x7 .x29 (60 : BitVec 13))) := by rw [root_getElem?_eq 2620 (by unfold codeLen; omega)]; rfl
theorem dec_2621 : (image.code[2621]?).bind decodeInstruction = some (.base (.SLLI .x30 .x7 (3 : BitVec 6))) := by rw [root_getElem?_eq 2621 (by unfold codeLen; omega)]; rfl
theorem dec_2622 : (image.code[2622]?).bind decodeInstruction = some (.base (.ADD .x31 .x5 .x30)) := by rw [root_getElem?_eq 2622 (by unfold codeLen; omega)]; rfl
theorem dec_2623 : (image.code[2623]?).bind decodeInstruction = some (.base (.LD .x10 .x31 (8 : BitVec 12))) := by rw [root_getElem?_eq 2623 (by unfold codeLen; omega)]; rfl
theorem dec_2624 : (image.code[2624]?).bind decodeInstruction = some (.base (.ADD .x31 .x28 .x30)) := by rw [root_getElem?_eq 2624 (by unfold codeLen; omega)]; rfl
theorem dec_2625 : (image.code[2625]?).bind decodeInstruction = some (.base (.LD .x11 .x31 (256 : BitVec 12))) := by rw [root_getElem?_eq 2625 (by unfold codeLen; omega)]; rfl
theorem dec_2626 : (image.code[2626]?).bind decodeInstruction = some (.base (.SUB .x12 .x10 .x11)) := by rw [root_getElem?_eq 2626 (by unfold codeLen; omega)]; rfl
theorem dec_2627 : (image.code[2627]?).bind decodeInstruction = some (.base (.SRAI .x12 .x12 (1 : BitVec 6))) := by rw [root_getElem?_eq 2627 (by unfold codeLen; omega)]; rfl
theorem dec_2628 : (image.code[2628]?).bind decodeInstruction = some (.base (.OR .x6 .x6 .x12)) := by rw [root_getElem?_eq 2628 (by unfold codeLen; omega)]; rfl
theorem dec_2629 : (image.code[2629]?).bind decodeInstruction = some (.base (.SD .x31 .x12 (640 : BitVec 12))) := by rw [root_getElem?_eq 2629 (by unfold codeLen; omega)]; rfl
theorem dec_2630 : (image.code[2630]?).bind decodeInstruction = some (.base (.ADD .x12 .x10 .x11)) := by rw [root_getElem?_eq 2630 (by unfold codeLen; omega)]; rfl
theorem dec_2631 : (image.code[2631]?).bind decodeInstruction = some (.base (.SRAI .x12 .x12 (1 : BitVec 6))) := by rw [root_getElem?_eq 2631 (by unfold codeLen; omega)]; rfl
theorem dec_2632 : (image.code[2632]?).bind decodeInstruction = some (.base (.SD .x31 .x12 (1024 : BitVec 12))) := by rw [root_getElem?_eq 2632 (by unfold codeLen; omega)]; rfl
theorem dec_2633 : (image.code[2633]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (1 : BitVec 12))) := by rw [root_getElem?_eq 2633 (by unfold codeLen; omega)]; rfl
theorem dec_2634 : (image.code[2634]?).bind decodeInstruction = some (.base (.JAL .x0 (2097096 : BitVec 21))) := by rw [root_getElem?_eq 2634 (by unfold codeLen; omega)]; rfl
theorem dec_2635 : (image.code[2635]?).bind decodeInstruction = some (.base (.BEQ .x6 .x0 (96 : BitVec 13))) := by rw [root_getElem?_eq 2635 (by unfold codeLen; omega)]; rfl
theorem dec_2636 : (image.code[2636]?).bind decodeInstruction = some (.base (.JAL .x1 (2095748 : BitVec 21))) := by rw [root_getElem?_eq 2636 (by unfold codeLen; omega)]; rfl
theorem dec_2637 : (image.code[2637]?).bind decodeInstruction = some (.base (.JAL .x30 (2094304 : BitVec 21))) := by rw [root_getElem?_eq 2637 (by unfold codeLen; omega)]; rfl
theorem dec_2638 : (image.code[2638]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (1952 : BitVec 12))) := by rw [root_getElem?_eq 2638 (by unfold codeLen; omega)]; rfl
theorem dec_2639 : (image.code[2639]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2639 (by unfold codeLen; omega)]; rfl
theorem dec_2640 : (image.code[2640]?).bind decodeInstruction = some (.base (.ADDI .x11 .x28 (128 : BitVec 12))) := by rw [root_getElem?_eq 2640 (by unfold codeLen; omega)]; rfl
theorem dec_2641 : (image.code[2641]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2641 (by unfold codeLen; omega)]; rfl
theorem dec_2642 : (image.code[2642]?).bind decodeInstruction = some (.base (.JAL .x1 (2087308 : BitVec 21))) := by rw [root_getElem?_eq 2642 (by unfold codeLen; omega)]; rfl
theorem dec_2643 : (image.code[2643]?).bind decodeInstruction = some (.base (.BGE .x10 .x0 (64 : BitVec 13))) := by rw [root_getElem?_eq 2643 (by unfold codeLen; omega)]; rfl
theorem dec_2644 : (image.code[2644]?).bind decodeInstruction = some (.base (.JAL .x30 (2094276 : BitVec 21))) := by rw [root_getElem?_eq 2644 (by unfold codeLen; omega)]; rfl
theorem dec_2645 : (image.code[2645]?).bind decodeInstruction = some (.base (.ADDI .x10 .x28 (128 : BitVec 12))) := by rw [root_getElem?_eq 2645 (by unfold codeLen; omega)]; rfl
theorem dec_2646 : (image.code[2646]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (1952 : BitVec 12))) := by rw [root_getElem?_eq 2646 (by unfold codeLen; omega)]; rfl
theorem dec_2647 : (image.code[2647]?).bind decodeInstruction = some (.base (.ADD .x11 .x28 .x11)) := by rw [root_getElem?_eq 2647 (by unfold codeLen; omega)]; rfl
theorem dec_2648 : (image.code[2648]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2648 (by unfold codeLen; omega)]; rfl
theorem dec_2649 : (image.code[2649]?).bind decodeInstruction = some (.base (.JAL .x1 (2086952 : BitVec 21))) := by rw [root_getElem?_eq 2649 (by unfold codeLen; omega)]; rfl
theorem dec_2650 : (image.code[2650]?).bind decodeInstruction = some (.base (.JAL .x30 (2094252 : BitVec 21))) := by rw [root_getElem?_eq 2650 (by unfold codeLen; omega)]; rfl
theorem dec_2651 : (image.code[2651]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 2651 (by unfold codeLen; omega)]; rfl
theorem dec_2652 : (image.code[2652]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (72 : BitVec 12))) := by rw [root_getElem?_eq 2652 (by unfold codeLen; omega)]; rfl
theorem dec_2653 : (image.code[2653]?).bind decodeInstruction = some (.base (.JAL .x30 (2092320 : BitVec 21))) := by rw [root_getElem?_eq 2653 (by unfold codeLen; omega)]; rfl
theorem dec_2654 : (image.code[2654]?).bind decodeInstruction = some (.base (.ADDI .x10 .x28 (336 : BitVec 12))) := by rw [root_getElem?_eq 2654 (by unfold codeLen; omega)]; rfl
theorem dec_2655 : (image.code[2655]?).bind decodeInstruction = some (.base (.JAL .x30 (2094232 : BitVec 21))) := by rw [root_getElem?_eq 2655 (by unfold codeLen; omega)]; rfl
theorem dec_2656 : (image.code[2656]?).bind decodeInstruction = some (.base (.ADDI .x11 .x28 (640 : BitVec 12))) := by rw [root_getElem?_eq 2656 (by unfold codeLen; omega)]; rfl
theorem dec_2657 : (image.code[2657]?).bind decodeInstruction = some (.base (.LD .x12 .x28 (64 : BitVec 12))) := by rw [root_getElem?_eq 2657 (by unfold codeLen; omega)]; rfl
theorem dec_2658 : (image.code[2658]?).bind decodeInstruction = some (.base (.JAL .x1 (2086916 : BitVec 21))) := by rw [root_getElem?_eq 2658 (by unfold codeLen; omega)]; rfl
theorem dec_2659 : (image.code[2659]?).bind decodeInstruction = some (.base (.JAL .x30 (2094216 : BitVec 21))) := by rw [root_getElem?_eq 2659 (by unfold codeLen; omega)]; rfl
theorem dec_2660 : (image.code[2660]?).bind decodeInstruction = some (.base (.ADDI .x10 .x28 (256 : BitVec 12))) := by rw [root_getElem?_eq 2660 (by unfold codeLen; omega)]; rfl
theorem dec_2661 : (image.code[2661]?).bind decodeInstruction = some (.base (.ADDI .x11 .x28 (1024 : BitVec 12))) := by rw [root_getElem?_eq 2661 (by unfold codeLen; omega)]; rfl
theorem dec_2662 : (image.code[2662]?).bind decodeInstruction = some (.base (.LD .x12 .x28 (64 : BitVec 12))) := by rw [root_getElem?_eq 2662 (by unfold codeLen; omega)]; rfl
theorem dec_2663 : (image.code[2663]?).bind decodeInstruction = some (.base (.JAL .x1 (2086896 : BitVec 21))) := by rw [root_getElem?_eq 2663 (by unfold codeLen; omega)]; rfl
theorem dec_2664 : (image.code[2664]?).bind decodeInstruction = some (.base (.JAL .x30 (2094196 : BitVec 21))) := by rw [root_getElem?_eq 2664 (by unfold codeLen; omega)]; rfl
theorem dec_2665 : (image.code[2665]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (48 : BitVec 12))) := by rw [root_getElem?_eq 2665 (by unfold codeLen; omega)]; rfl
theorem dec_2666 : (image.code[2666]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2666 (by unfold codeLen; omega)]; rfl
theorem dec_2667 : (image.code[2667]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 2667 (by unfold codeLen; omega)]; rfl
theorem dec_2668 : (image.code[2668]?).bind decodeInstruction = some (.base (.JAL .x0 (2096808 : BitVec 21))) := by rw [root_getElem?_eq 2668 (by unfold codeLen; omega)]; rfl
theorem dec_2669 : (image.code[2669]?).bind decodeInstruction = some (.base (.JAL .x30 (2094176 : BitVec 21))) := by rw [root_getElem?_eq 2669 (by unfold codeLen; omega)]; rfl
theorem dec_2670 : (image.code[2670]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (32 : BitVec 12))) := by rw [root_getElem?_eq 2670 (by unfold codeLen; omega)]; rfl
theorem dec_2671 : (image.code[2671]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2671 (by unfold codeLen; omega)]; rfl
theorem dec_2672 : (image.code[2672]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (32 : BitVec 12))) := by rw [root_getElem?_eq 2672 (by unfold codeLen; omega)]; rfl
theorem dec_2673 : (image.code[2673]?).bind decodeInstruction = some (.base (.BNE .x5 .x0 (7780 : BitVec 13))) := by rw [root_getElem?_eq 2673 (by unfold codeLen; omega)]; rfl
theorem dec_2674 : (image.code[2674]?).bind decodeInstruction = some (.base (.LD .x6 .x28 (40 : BitVec 12))) := by rw [root_getElem?_eq 2674 (by unfold codeLen; omega)]; rfl
theorem dec_2675 : (image.code[2675]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (1 : BitVec 12))) := by rw [root_getElem?_eq 2675 (by unfold codeLen; omega)]; rfl
theorem dec_2676 : (image.code[2676]?).bind decodeInstruction = some (.base (.SD .x28 .x6 (40 : BitVec 12))) := by rw [root_getElem?_eq 2676 (by unfold codeLen; omega)]; rfl
theorem dec_2677 : (image.code[2677]?).bind decodeInstruction = some (.base (.JAL .x0 (2096724 : BitVec 21))) := by rw [root_getElem?_eq 2677 (by unfold codeLen; omega)]; rfl
theorem dec_2678 : (image.code[2678]?).bind decodeInstruction = some (.base (.JAL .x30 (2094140 : BitVec 21))) := by rw [root_getElem?_eq 2678 (by unfold codeLen; omega)]; rfl
theorem dec_2679 : (image.code[2679]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (1920 : BitVec 12))) := by rw [root_getElem?_eq 2679 (by unfold codeLen; omega)]; rfl
theorem dec_2680 : (image.code[2680]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)) := by rw [root_getElem?_eq 2680 (by unfold codeLen; omega)]; rfl
theorem dec_2681 : (image.code[2681]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 2681 (by unfold codeLen; omega)]; rfl
theorem dec_2682 : (image.code[2682]?).bind decodeInstruction = some (.base (.LUI .x12 (1 : BitVec 20))) := by rw [root_getElem?_eq 2682 (by unfold codeLen; omega)]; rfl
theorem dec_2683 : (image.code[2683]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (775 : BitVec 12))) := by rw [root_getElem?_eq 2683 (by unfold codeLen; omega)]; rfl
theorem dec_2684 : (image.code[2684]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 2684 (by unfold codeLen; omega)]; rfl
theorem dec_2685 : (image.code[2685]?).bind decodeInstruction = some (.base (.JAL .x1 (2089440 : BitVec 21))) := by rw [root_getElem?_eq 2685 (by unfold codeLen; omega)]; rfl
theorem dec_2686 : (image.code[2686]?).bind decodeInstruction = some (.base (.JAL .x30 (2094108 : BitVec 21))) := by rw [root_getElem?_eq 2686 (by unfold codeLen; omega)]; rfl
theorem dec_2687 : (image.code[2687]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1920 : BitVec 12))) := by rw [root_getElem?_eq 2687 (by unfold codeLen; omega)]; rfl
theorem dec_2688 : (image.code[2688]?).bind decodeInstruction = some (.base (.ADD .x5 .x28 .x5)) := by rw [root_getElem?_eq 2688 (by unfold codeLen; omega)]; rfl
theorem dec_2689 : (image.code[2689]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 2689 (by unfold codeLen; omega)]; rfl
theorem dec_2690 : (image.code[2690]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (8 : BitVec 12))) := by rw [root_getElem?_eq 2690 (by unfold codeLen; omega)]; rfl
theorem dec_2691 : (image.code[2691]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (12 : BitVec 6))) := by rw [root_getElem?_eq 2691 (by unfold codeLen; omega)]; rfl
theorem dec_2692 : (image.code[2692]?).bind decodeInstruction = some (.base (.SLLI .x29 .x7 (52 : BitVec 6))) := by rw [root_getElem?_eq 2692 (by unfold codeLen; omega)]; rfl
theorem dec_2693 : (image.code[2693]?).bind decodeInstruction = some (.base (.OR .x6 .x6 .x29)) := by rw [root_getElem?_eq 2693 (by unfold codeLen; omega)]; rfl
theorem dec_2694 : (image.code[2694]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 2694 (by unfold codeLen; omega)]; rfl
theorem dec_2695 : (image.code[2695]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (16 : BitVec 12))) := by rw [root_getElem?_eq 2695 (by unfold codeLen; omega)]; rfl
theorem dec_2696 : (image.code[2696]?).bind decodeInstruction = some (.base (.SRLI .x7 .x7 (12 : BitVec 6))) := by rw [root_getElem?_eq 2696 (by unfold codeLen; omega)]; rfl
theorem dec_2697 : (image.code[2697]?).bind decodeInstruction = some (.base (.SLLI .x29 .x6 (52 : BitVec 6))) := by rw [root_getElem?_eq 2697 (by unfold codeLen; omega)]; rfl
theorem dec_2698 : (image.code[2698]?).bind decodeInstruction = some (.base (.OR .x7 .x7 .x29)) := by rw [root_getElem?_eq 2698 (by unfold codeLen; omega)]; rfl
theorem dec_2699 : (image.code[2699]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (8 : BitVec 12))) := by rw [root_getElem?_eq 2699 (by unfold codeLen; omega)]; rfl
theorem dec_2700 : (image.code[2700]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 2700 (by unfold codeLen; omega)]; rfl
theorem dec_2701 : (image.code[2701]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (12 : BitVec 6))) := by rw [root_getElem?_eq 2701 (by unfold codeLen; omega)]; rfl
theorem dec_2702 : (image.code[2702]?).bind decodeInstruction = some (.base (.SLLI .x29 .x7 (52 : BitVec 6))) := by rw [root_getElem?_eq 2702 (by unfold codeLen; omega)]; rfl
theorem dec_2703 : (image.code[2703]?).bind decodeInstruction = some (.base (.OR .x6 .x6 .x29)) := by rw [root_getElem?_eq 2703 (by unfold codeLen; omega)]; rfl
theorem dec_2704 : (image.code[2704]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (16 : BitVec 12))) := by rw [root_getElem?_eq 2704 (by unfold codeLen; omega)]; rfl
theorem dec_2705 : (image.code[2705]?).bind decodeInstruction = some (.base (.SRLI .x7 .x7 (12 : BitVec 6))) := by rw [root_getElem?_eq 2705 (by unfold codeLen; omega)]; rfl
theorem dec_2706 : (image.code[2706]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (24 : BitVec 12))) := by rw [root_getElem?_eq 2706 (by unfold codeLen; omega)]; rfl
theorem dec_2707 : (image.code[2707]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (24 : BitVec 12))) := by rw [root_getElem?_eq 2707 (by unfold codeLen; omega)]; rfl
theorem dec_2708 : (image.code[2708]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2708 (by unfold codeLen; omega)]; rfl
theorem dec_2709 : (image.code[2709]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 2709 (by unfold codeLen; omega)]; rfl
theorem dec_2710 : (image.code[2710]?).bind decodeInstruction = some (.base (.JAL .x0 (2096556 : BitVec 21))) := by rw [root_getElem?_eq 2710 (by unfold codeLen; omega)]; rfl
theorem dec_2711 : (image.code[2711]?).bind decodeInstruction = some (.base (.LD .x10 .x28 (72 : BitVec 12))) := by rw [root_getElem?_eq 2711 (by unfold codeLen; omega)]; rfl
theorem dec_2712 : (image.code[2712]?).bind decodeInstruction = some (.base (.LD .x1 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 2712 (by unfold codeLen; omega)]; rfl
theorem dec_2713 : (image.code[2713]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2713 (by unfold codeLen; omega)]; rfl
theorem dec_2714 : (image.code[2714]?).bind decodeInstruction = some (.base (.JAL .x30 (2092076 : BitVec 21))) := by rw [root_getElem?_eq 2714 (by unfold codeLen; omega)]; rfl
theorem dec_2715 : (image.code[2715]?).bind decodeInstruction = some (.base (.SD .x28 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2715 (by unfold codeLen; omega)]; rfl
theorem dec_2716 : (image.code[2716]?).bind decodeInstruction = some (.base (.JAL .x1 (2090156 : BitVec 21))) := by rw [root_getElem?_eq 2716 (by unfold codeLen; omega)]; rfl
theorem dec_2717 : (image.code[2717]?).bind decodeInstruction = some (.base (.JAL .x30 (2093984 : BitVec 21))) := by rw [root_getElem?_eq 2717 (by unfold codeLen; omega)]; rfl
theorem dec_2718 : (image.code[2718]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 2718 (by unfold codeLen; omega)]; rfl
theorem dec_2719 : (image.code[2719]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (88 : BitVec 12))) := by rw [root_getElem?_eq 2719 (by unfold codeLen; omega)]; rfl
theorem dec_2720 : (image.code[2720]?).bind decodeInstruction = some (.base (.JAL .x30 (2093972 : BitVec 21))) := by rw [root_getElem?_eq 2720 (by unfold codeLen; omega)]; rfl
theorem dec_2721 : (image.code[2721]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (88 : BitVec 12))) := by rw [root_getElem?_eq 2721 (by unfold codeLen; omega)]; rfl
theorem dec_2722 : (image.code[2722]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (12 : BitVec 12))) := by rw [root_getElem?_eq 2722 (by unfold codeLen; omega)]; rfl
theorem dec_2723 : (image.code[2723]?).bind decodeInstruction = some (.base (.BGEU .x5 .x6 (140 : BitVec 13))) := by rw [root_getElem?_eq 2723 (by unfold codeLen; omega)]; rfl
theorem dec_2724 : (image.code[2724]?).bind decodeInstruction = some (.base (.JAL .x30 (2092036 : BitVec 21))) := by rw [root_getElem?_eq 2724 (by unfold codeLen; omega)]; rfl
theorem dec_2725 : (image.code[2725]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (24 : BitVec 12))) := by rw [root_getElem?_eq 2725 (by unfold codeLen; omega)]; rfl
theorem dec_2726 : (image.code[2726]?).bind decodeInstruction = some (.base (.JAL .x30 (2092028 : BitVec 21))) := by rw [root_getElem?_eq 2726 (by unfold codeLen; omega)]; rfl
theorem dec_2727 : (image.code[2727]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (24 : BitVec 12))) := by rw [root_getElem?_eq 2727 (by unfold codeLen; omega)]; rfl
theorem dec_2728 : (image.code[2728]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2728 (by unfold codeLen; omega)]; rfl
theorem dec_2729 : (image.code[2729]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (96 : BitVec 13))) := by rw [root_getElem?_eq 2729 (by unfold codeLen; omega)]; rfl
theorem dec_2730 : (image.code[2730]?).bind decodeInstruction = some (.base (.SUB .x7 .x8 .x5)) := by rw [root_getElem?_eq 2730 (by unfold codeLen; omega)]; rfl
theorem dec_2731 : (image.code[2731]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (44 : BitVec 12))) := by rw [root_getElem?_eq 2731 (by unfold codeLen; omega)]; rfl
theorem dec_2732 : (image.code[2732]?).bind decodeInstruction = some (.base (.BLT .x7 .x6 (8 : BitVec 13))) := by rw [root_getElem?_eq 2732 (by unfold codeLen; omega)]; rfl
theorem dec_2733 : (image.code[2733]?).bind decodeInstruction = some (.base (.ADDI .x7 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 2733 (by unfold codeLen; omega)]; rfl
theorem dec_2734 : (image.code[2734]?).bind decodeInstruction = some (.base (.SD .x28 .x7 (32 : BitVec 12))) := by rw [root_getElem?_eq 2734 (by unfold codeLen; omega)]; rfl
theorem dec_2735 : (image.code[2735]?).bind decodeInstruction = some (.base (.ADDI .x10 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 2735 (by unfold codeLen; omega)]; rfl
theorem dec_2736 : (image.code[2736]?).bind decodeInstruction = some (.base (.ADDI .x11 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 2736 (by unfold codeLen; omega)]; rfl
theorem dec_2737 : (image.code[2737]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (27 : BitVec 12))) := by rw [root_getElem?_eq 2737 (by unfold codeLen; omega)]; rfl
theorem dec_2738 : (image.code[2738]?).bind decodeInstruction = some (.base (.BLT .x7 .x6 (12 : BitVec 13))) := by rw [root_getElem?_eq 2738 (by unfold codeLen; omega)]; rfl
theorem dec_2739 : (image.code[2739]?).bind decodeInstruction = some (.base (.JAL .x1 (2095936 : BitVec 21))) := by rw [root_getElem?_eq 2739 (by unfold codeLen; omega)]; rfl
theorem dec_2740 : (image.code[2740]?).bind decodeInstruction = some (.base (.JAL .x0 (8 : BitVec 21))) := by rw [root_getElem?_eq 2740 (by unfold codeLen; omega)]; rfl
theorem dec_2741 : (image.code[2741]?).bind decodeInstruction = some (.base (.JAL .x1 (2091996 : BitVec 21))) := by rw [root_getElem?_eq 2741 (by unfold codeLen; omega)]; rfl
theorem dec_2742 : (image.code[2742]?).bind decodeInstruction = some (.base (.BEQ .x10 .x0 (24 : BitVec 13))) := by rw [root_getElem?_eq 2742 (by unfold codeLen; omega)]; rfl
theorem dec_2743 : (image.code[2743]?).bind decodeInstruction = some (.base (.JAL .x30 (2091960 : BitVec 21))) := by rw [root_getElem?_eq 2743 (by unfold codeLen; omega)]; rfl
theorem dec_2744 : (image.code[2744]?).bind decodeInstruction = some (.base (.LD .x10 .x28 (24 : BitVec 12))) := by rw [root_getElem?_eq 2744 (by unfold codeLen; omega)]; rfl
theorem dec_2745 : (image.code[2745]?).bind decodeInstruction = some (.base (.LD .x11 .x28 (32 : BitVec 12))) := by rw [root_getElem?_eq 2745 (by unfold codeLen; omega)]; rfl
theorem dec_2746 : (image.code[2746]?).bind decodeInstruction = some (.base (.JAL .x1 (2093236 : BitVec 21))) := by rw [root_getElem?_eq 2746 (by unfold codeLen; omega)]; rfl
theorem dec_2747 : (image.code[2747]?).bind decodeInstruction = some (.base (.JAL .x1 (2090032 : BitVec 21))) := by rw [root_getElem?_eq 2747 (by unfold codeLen; omega)]; rfl
theorem dec_2748 : (image.code[2748]?).bind decodeInstruction = some (.base (.JAL .x30 (2091940 : BitVec 21))) := by rw [root_getElem?_eq 2748 (by unfold codeLen; omega)]; rfl
theorem dec_2749 : (image.code[2749]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (24 : BitVec 12))) := by rw [root_getElem?_eq 2749 (by unfold codeLen; omega)]; rfl
theorem dec_2750 : (image.code[2750]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2750 (by unfold codeLen; omega)]; rfl
theorem dec_2751 : (image.code[2751]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 2751 (by unfold codeLen; omega)]; rfl
theorem dec_2752 : (image.code[2752]?).bind decodeInstruction = some (.base (.JAL .x0 (2097048 : BitVec 21))) := by rw [root_getElem?_eq 2752 (by unfold codeLen; omega)]; rfl
theorem dec_2753 : (image.code[2753]?).bind decodeInstruction = some (.base (.JAL .x30 (2093840 : BitVec 21))) := by rw [root_getElem?_eq 2753 (by unfold codeLen; omega)]; rfl
theorem dec_2754 : (image.code[2754]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (88 : BitVec 12))) := by rw [root_getElem?_eq 2754 (by unfold codeLen; omega)]; rfl
theorem dec_2755 : (image.code[2755]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 2755 (by unfold codeLen; omega)]; rfl
theorem dec_2756 : (image.code[2756]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (88 : BitVec 12))) := by rw [root_getElem?_eq 2756 (by unfold codeLen; omega)]; rfl
theorem dec_2757 : (image.code[2757]?).bind decodeInstruction = some (.base (.JAL .x0 (2097004 : BitVec 21))) := by rw [root_getElem?_eq 2757 (by unfold codeLen; omega)]; rfl
theorem dec_2758 : (image.code[2758]?).bind decodeInstruction = some (.base (.JAL .x30 (2091900 : BitVec 21))) := by rw [root_getElem?_eq 2758 (by unfold codeLen; omega)]; rfl
theorem dec_2759 : (image.code[2759]?).bind decodeInstruction = some (.base (.LD .x1 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 2759 (by unfold codeLen; omega)]; rfl
theorem dec_2760 : (image.code[2760]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2760 (by unfold codeLen; omega)]; rfl

end HermiteSVP.Gen
