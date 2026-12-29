import IntermediateMachine.A3.Machine
/-! S/K combinators, produced by a program (bracket abstraction). The original lambda term is given above each of them. -/
namespace A3
infixl:70 " ⬝ " => Tm.app
def I : Tm := .S ⬝ .K ⬝ .K
/-- successor: `\n a b. b n` -/
def SC : Tm := .S ⬝ (.K ⬝ .K) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ I)) ⬝ .K)
/-- list h :: t: `\h t a b. b h t` -/
def CN : Tm := .S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .K))) ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ .K) ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ I)) ⬝ .K)))) ⬝ (.K ⬝ .K))
/-- double, to be applied to itself: `\x n a b. n a (\p. b (SC (x x p)))` -/
def DL : Tm := .S ⬝ (.K ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .S))) ⬝ (.S ⬝ (.K ⬝ .K)))))) ⬝ (.S ⬝ (.K ⬝ .K) ⬝ (.S ⬝ (.K ⬝ .K) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ .K))) ⬝ (.S ⬝ (.K ⬝ .K) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ SC))) ⬝ (.S ⬝ I ⬝ I))))))
/-- native numeral -> coded number, to be applied to itself: `\x s a b. s (K I) (K (b (x x (s I)))) a` -/
def GA : Tm := .S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .S))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .K))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .S))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ .K) ⬝ (.S ⬝ I ⬝ (.K ⬝ (.K ⬝ I))))))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .K))))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ (.S ⬝ I)))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .K))) ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ .K) ⬝ (.S ⬝ I ⬝ I))) ⬝ (.K ⬝ (.S ⬝ I ⬝ (.K ⬝ I)))))))))))) ⬝ (.K ⬝ (.K ⬝ .K))
/-- continuation of fix, to be applied to itself: `\x f k l. l K K k (K (f (x x f k))) (l K (K I))` -/
def TH : Tm := .S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .S))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .S))))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.S ⬝ (.S ⬝ I ⬝ (.K ⬝ .K)) ⬝ (.K ⬝ .K)))) ⬝ .K)))))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .K))))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .K))))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ .K))) ⬝ (.S ⬝ I ⬝ I)))))))) ⬝ (.K ⬝ (.K ⬝ (.K ⬝ (.S ⬝ (.S ⬝ I ⬝ (.K ⬝ .K)) ⬝ (.K ⬝ (.K ⬝ I))))))
/-- zero': `\k v. k (CN K v)` -/
def cZ : Tm := .S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ .K) ⬝ (.K ⬝ (CN ⬝ .K))
/-- succ: `\k v. k (CN (SC (v K K)) K)` -/
def cS : Tm := .S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ .K) ⬝ (.K ⬝ (.S ⬝ (.S ⬝ (.K ⬝ CN) ⬝ (.S ⬝ (.K ⬝ SC) ⬝ (.S ⬝ (.S ⬝ I ⬝ (.K ⬝ .K)) ⬝ (.K ⬝ .K)))) ⬝ (.K ⬝ .K)))
/-- tail: `\k v. k (v K (K I))` -/
def cT : Tm := .S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ .K) ⬝ (.K ⬝ (.S ⬝ (.S ⬝ I ⬝ (.K ⬝ .K)) ⬝ (.K ⬝ (.K ⬝ I))))
/-- cons: `\k v. F (\l. G (\m. k (CN (l K K) m)) v) v` -/
def cC (F G : Tm) : Tm := .S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ F))) ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ .K) ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ G))) ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ .K) ⬝ (.S ⬝ (.K ⬝ .S) ⬝ .K))) ⬝ (.K ⬝ (.S ⬝ (.K ⬝ CN) ⬝ (.S ⬝ (.S ⬝ I ⬝ (.K ⬝ .K)) ⬝ (.K ⬝ .K))))))))) ⬝ (.K ⬝ .K)))) ⬝ (.K ⬝ I)
/-- comp: `\k. G (F k)` -/
def cP (F G : Tm) : Tm := .S ⬝ (.K ⬝ G) ⬝ F
/-- case: `\k v. v K K (F k (v K (K I))) (\y. G k (CN y (v K (K I))))` -/
def cA (F G : Tm) : Tm := .S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.S ⬝ (.S ⬝ I ⬝ (.K ⬝ .K)) ⬝ (.K ⬝ .K)))) ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ .K) ⬝ F)) ⬝ (.K ⬝ (.S ⬝ (.S ⬝ I ⬝ (.K ⬝ .K)) ⬝ (.K ⬝ (.K ⬝ I))))))) ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ .K) ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ .K) ⬝ G)))) ⬝ (.K ⬝ (.S ⬝ (.K ⬝ (.S ⬝ CN)) ⬝ (.S ⬝ (.K ⬝ .K) ⬝ (.S ⬝ (.S ⬝ I ⬝ (.K ⬝ .K)) ⬝ (.K ⬝ (.K ⬝ I)))))))
/-- fix: `\k v. F (TH TH F k) v` -/
def cF (F : Tm) : Tm := .S ⬝ (.K ⬝ F) ⬝ (TH ⬝ TH ⬝ F)
/-- program: arguments = code of y, then a numeral: `\n s. C (K K) (CN (GA GA s) (CN n K))` -/
def MA (C : Tm) : Tm := .S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ (C ⬝ (.K ⬝ .K))))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.S ⬝ (.K ⬝ CN) ⬝ (GA ⬝ GA)))) ⬝ (.S ⬝ (.K ⬝ .K) ⬝ (.S ⬝ CN ⬝ (.K ⬝ .K))))
end A3
