import IntermediateMachine.A3.Term.Halting
import IntermediateMachine.A4.Univ
/-! The 650-bit term, as a string and cut into named pieces. The kernel checks that the string reads as `mainTerm`.
Lambda terms, their binary code (`IsCode`), weak head reduction (`HasWHNF`), inputs (`listTerm`) and `HaltCodes` are those of
`A3/Term/Definitions.lean` and `A3/Term/Halting.lean`. -/
namespace A4.Term
open A3.Term

/-- THE TERM, as a string of 650 bits. -/
def termString : String :=
  "01010100000001010110000000000110000101011001111101111111001011111111101111011111000000101110111111111001010111111111110110111110100000000101010101111100000000000011000010101101110010111110000110000101111111101111111111111011111111001111111111101111111111001011111110000111111100001101100111110000010111010100101110000101111110000000000111000010111110000000010111011110010111111111011101011001011011111100000000110000010011111000000101100000110110000010000001100001110000111110000001011111011100001011011101100000010111000000110000001101111000010110000001100000011000000101111111011000010111111011100000011001011110110111101100001000110100001110011010"

/-- K -/
def tK : Lam := (.lam (.lam (.app (.var 0) (.lam (.lam (.app (.var 0) (.var 3)))))))
/-- S, call by value -/
def tS : Lam := (.lam (.lam (.app (.var 0) (.lam (.lam (.app (.var 0) (.lam (.lam (.app (.app (.var 5) (.var 1)) (.lam (.app (.app (.var 4) (.var 2)) (.lam (.lam (.app (.var 0) (.app (.app (.var 2) (.var 1)) (.var 3))))))))))))))))
/-- the combinator X -/
def tX : Lam := (.lam (.lam (.app (.app (.var 1) tK) (.lam (.app (.app (.var 0) tS) (.var 1))))))
/-- delayed application, under y x q k -/
def tApp : Lam := (.lam (.lam (.app (.app (.var 3) (.var 2)) (.lam (.app (.app (.var 0) (.var 2)) (.var 1))))))
def tPy : Lam := (.lam (.app (.var 3) tApp))
def tPx : Lam := (.lam (.app (.var 1) tPy))
/-- P k q = q (x. q (y. k (x y))) -/
def tP : Lam := (.lam (.lam (.app (.var 0) tPx)))
/-- the next enumerator, under b w G k E -/
def tG : Lam := (.lam (.lam (.app (.app (.var 1) (.var 8)) (.app (.app (.app (.var 9) (.var 1)) (.var 4)) (.var 0)))))
def tEb : Lam := (.lam (.app (.app (.app (.var 0) (.app (.var 3) (.var 6))) (.app (.app (.var 7) (.var 3)) (.var 4))) tG))
/-- the reader -/
def tE : Lam := (.lam (.lam (.lam (.lam (.app (.var 0) tEb)))))
/-- handler of a tick of a watcher -/
def tA : Lam := (.lam (.lam (.lam (.app (.app (.var 1) (.var 3)) (.app (.app (.var 7) (.var 2)) (.var 0))))))
def tMc : Lam := (.lam (.app (.app (.var 3) tA) (.var 1)))
/-- a watcher -/
def tM : Lam := (.lam (.lam (.lam (.lam (.app (.var 1) tMc)))))
/-- bottom of the stack of a watcher -/
def tBW : Lam := (.lam (.lam (.lam (.app (.var 0) (.lam (.lam (.var 0)))))))
def tEnd : Lam := (.lam (.lam (.app (.app (.var 0) (.lam (.lam (.var 1)))) (.var 1))))
/-- starts a watcher -/
def tW : Lam := (.lam (.app (.app (.var 4) tM) (.app (.app (.var 0) (.var 5)) tBW)))
/-- next v -/
def tNv : Lam := (.lam (.app (.var 5) (.lam (.app (.var 0) (.var 1)))))
/-- tail of q -/
def tTl : Lam := (.app (.var 3) (.lam (.lam (.var 0))))
/-- handler of a tick of the row -/
def tH : Lam := (.app (.app (.var 5) tNv) tTl)
def tRe : Lam := (.lam (.app (.app (.var 6) (.var 12)) (.var 7)))
def tRh : Lam := (.lam (.app (.var 0) tRe))
/-- the restart -/
def tR : Lam := (.app (.app (.var 3) tRh) (.app (.var 9) (.var 9)))
def tLc : Lam := (.lam (.app (.app (.app (.var 0) (.var 2)) tR) tH))
/-- the loop -/
def tL : Lam := (.lam (.lam (.lam (.lam (.lam (.app (.var 0) tLc))))))
/-- the watchers of a row -/
def tWS : Lam := (.app (.app (.var 1) tW) (.app (.var 3) tEnd))
def tRow : Lam := (.lam (.lam (.lam (.app (.app (.app (.app (.app (.var 3) tL) (.var 2)) (.var 0)) (.var 0)) tWS))))
def mainTerm : Lam := (.app (.app (.app (.lam (.lam (.lam (.app (.app (.app (.var 0) tE) tRow) (.lam (.lam (.var 0))))))) tP) tX) cY)

def chars : List Char := ['0','1','0','1','0','1','0','0','0','0','0','0','0','1','0','1','0','1','1','0','0','0','0','0','0','0','0','0','0','1','1','0','0','0','0','1','0','1','0','1','1','0','0','1','1','1','1','1','0','1','1','1','1','1','1','1','0','0','1','0','1','1','1','1','1','1','1','1','1','0','1','1','1','1','0','1','1','1','1','1','0','0','0','0','0','0','1','0','1','1','1','0','1','1','1','1','1','1','1','1','1','0','0','1','0','1','0','1','1','1','1','1','1','1','1','1','1','1','0','1','1','0','1','1','1','1','1','0','1','0','0','0','0','0','0','0','0','1','0','1','0','1','0','1','0','1','1','1','1','1','0','0','0','0','0','0','0','0','0','0','0','0','1','1','0','0','0','0','1','0','1','0','1','1','0','1','1','1','0','0','1','0','1','1','1','1','1','0','0','0','0','1','1','0','0','0','0','1','0','1','1','1','1','1','1','1','1','0','1','1','1','1','1','1','1','1','1','1','1','1','1','0','1','1','1','1','1','1','1','1','0','0','1','1','1','1','1','1','1','1','1','1','1','0','1','1','1','1','1','1','1','1','1','1','0','0','1','0','1','1','1','1','1','1','1','0','0','0','0','1','1','1','1','1','1','1','0','0','0','0','1','1','0','1','1','0','0','1','1','1','1','1','0','0','0','0','0','1','0','1','1','1','0','1','0','1','0','0','1','0','1','1','1','0','0','0','0','1','0','1','1','1','1','1','1','0','0','0','0','0','0','0','0','0','0','1','1','1','0','0','0','0','1','0','1','1','1','1','1','0','0','0','0','0','0','0','0','1','0','1','1','1','0','1','1','1','1','0','0','1','0','1','1','1','1','1','1','1','1','1','0','1','1','1','0','1','0','1','1','0','0','1','0','1','1','0','1','1','1','1','1','1','0','0','0','0','0','0','0','0','1','1','0','0','0','0','0','1','0','0','1','1','1','1','1','0','0','0','0','0','0','1','0','1','1','0','0','0','0','0','1','1','0','1','1','0','0','0','0','0','1','0','0','0','0','0','0','1','1','0','0','0','0','1','1','1','0','0','0','0','1','1','1','1','1','0','0','0','0','0','0','1','0','1','1','1','1','1','0','1','1','1','0','0','0','0','1','0','1','1','0','1','1','1','0','1','1','0','0','0','0','0','0','1','0','1','1','1','0','0','0','0','0','0','1','1','0','0','0','0','0','0','1','1','0','1','1','1','1','0','0','0','0','1','0','1','1','0','0','0','0','0','0','1','1','0','0','0','0','0','0','1','1','0','0','0','0','0','0','1','0','1','1','1','1','1','1','1','0','1','1','0','0','0','0','1','0','1','1','1','1','1','1','0','1','1','1','0','0','0','0','0','0','1','1','0','0','1','0','1','1','1','1','0','1','1','0','1','1','1','1','0','1','1','0','0','0','0','1','0','0','0','1','1','0','1','0','0','0','0','1','1','1','0','0','1','1','0','1','0']
def bitList : List Bool := [false,true,false,true,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,false,true,false,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,false,false,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true,true,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,false,true,false,false,false,false,false,false,false,false,true,false,true,false,true,false,true,false,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,true,false,true,false,true,true,false,true,true,true,false,false,true,false,true,true,true,true,true,false,false,false,false,true,true,false,false,false,false,true,false,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,false,true,false,true,true,true,true,true,true,true,false,false,false,false,true,true,true,true,true,true,true,false,false,false,false,true,true,false,true,true,false,false,true,true,true,true,true,false,false,false,false,false,true,false,true,true,true,false,true,false,true,false,false,true,false,true,true,true,false,false,false,false,true,false,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,true,true,true,false,false,false,false,false,false,false,false,true,false,true,true,true,false,true,true,true,true,false,false,true,false,true,true,true,true,true,true,true,true,true,false,true,true,true,false,true,false,true,true,false,false,true,false,true,true,false,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true,true,false,false,false,false,false,true,true,false,true,true,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,false,true,true,true,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true,true,true,true,true,false,true,true,true,false,false,false,false,true,false,true,true,false,true,true,true,false,true,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,true,false,true,true,true,true,false,false,false,false,true,false,true,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,true,false,true,true,true,true,true,true,true,false,true,true,false,false,false,false,true,false,true,true,true,true,true,true,false,true,true,true,false,false,false,false,false,false,true,true,false,false,true,false,true,true,true,true,false,true,true,false,true,true,true,true,false,true,true,false,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,true,true,true,false,false,true,true,false,true,false]
set_option maxRecDepth 100000 in
theorem termString_chars : termString.toList = chars := String.toList_ofList (l := chars)
theorem chars_bits : chars.map (· == '1') = bitList := by decide +kernel
theorem chars_length : chars.length = 650 := by decide +kernel
theorem termString_length : termString.toList.length = 650 := by rw [termString_chars, chars_length]
theorem parse_bitList : parse 650 bitList = some (mainTerm, []) := by decide +kernel
theorem parse_termString : IsCode termString mainTerm := by
  unfold IsCode bits; rw [termString_length, termString_chars, chars_bits]; exact parse_bitList
theorem mainTerm_closed : FreeBelow 0 mainTerm := by decide +kernel
end A4.Term
