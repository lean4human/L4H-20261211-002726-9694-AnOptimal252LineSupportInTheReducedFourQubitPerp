import Target

open Finset

abbrev WBit := ZMod 2
abbrev WVec := PauliLabel 3
abbrev WLine := Finset WVec
abbrev WUp := PauliLabel 4

lemma w_twice (a : WBit) : a + a = 0 := by
  rw [← two_mul, show (2 : WBit) = 0 from rfl, zero_mul]

lemma w_twiceV {n : ℕ} (a : PauliLabel n) : a + a = 0 := by
  funext i
  exact Prod.ext (w_twice _) (w_twice _)

lemma w_symm {n : ℕ} (a b : PauliLabel n) :
    symplecticPair a b = symplecticPair b a := by
  unfold symplecticPair
  exact sum_congr rfl fun i _ => by ring

lemma w_self {n : ℕ} (a : PauliLabel n) : symplecticPair a a = 0 := by
  apply sum_eq_zero
  intro i _
  rw [mul_comm, w_twice]

lemma w_add {n : ℕ} (a b c : PauliLabel n) :
    symplecticPair a (b+c) = symplecticPair a b + symplecticPair a c := by
  unfold symplecticPair
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring

lemma w_nz {n : ℕ} {a b : PauliLabel n} (h : a ≠ b) : a+b ≠ 0 := by
  intro he
  exact h (add_right_cancel (he.trans (w_twiceV b).symm))

lemma w_ab {n : ℕ} {a b : PauliLabel n} (h : b ≠ 0) : a ≠ a+b :=
  fun he => h (add_left_cancel (he.symm.trans (add_zero a).symm))

lemma w_ba {n : ℕ} {a b : PauliLabel n} (h : a ≠ 0) : b ≠ a+b := by
  rw [add_comm]
  exact w_ab h

lemma w_mem {n : ℕ} {l : Finset (PauliLabel n)} :
    l ∈ isotropicLines n ↔ ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      symplecticPair a b = 0 ∧ l = {a,b,a+b} := by
  simp only [isotropicLines, pauliPoints, mem_biUnion, mem_erase, mem_univ,
    mem_image, mem_filter, and_true]
  constructor
  · rintro ⟨a,ha,b,⟨hb,hn,h⟩,he⟩
    exact ⟨a,b,ha,hb,hn,h,he.symm⟩
  · rintro ⟨a,b,ha,hb,hn,h,he⟩
    exact ⟨a,ha,b,⟨hb,hn,h⟩,he.symm⟩

lemma w_line_card {n : ℕ} {l : Finset (PauliLabel n)} (hl : l ∈ isotropicLines n) :
    l.card = 3 := by
  obtain ⟨a,b,ha,hb,hab,_,rfl⟩ := w_mem.mp hl
  simp [hab, w_ab (a := a) hb, w_ba (b := b) ha]

lemma w_line_pt {n : ℕ} {l : Finset (PauliLabel n)} (hl : l ∈ isotropicLines n)
    {p : PauliLabel n} (hp : p ∈ l) : p ≠ 0 := by
  obtain ⟨a,b,ha,hb,hab,_,rfl⟩ := w_mem.mp hl
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact w_nz hab

lemma w_thru {n : ℕ} {l : Finset (PauliLabel n)} (hl : l ∈ isotropicLines n)
    {p : PauliLabel n} (hp : p ∈ l) :
    ∃ b, b ≠ 0 ∧ p ≠ b ∧ symplecticPair p b = 0 ∧ l = {p,b,p+b} := by
  obtain ⟨a,b,ha,hb,hab,h,rfl⟩ := w_mem.mp hl
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact ⟨_,hb,hab,h,rfl⟩
  · refine ⟨a,ha,hab.symm,(w_symm _ _).trans h,?_⟩
    rw [add_comm p a, Finset.insert_comm]
  · refine ⟨b,hb,(w_ba ha).symm,?_,?_⟩
    · rw [w_symm,w_add,w_self,w_symm b a,h,add_zero]
    · rw [add_assoc,w_twiceV,add_zero]
      ext x
      simp only [mem_insert, mem_singleton]
      rw [← or_assoc, or_comm]
      exact or_congr Iff.rfl or_comm

lemma w_two {n : ℕ} {l : Finset (PauliLabel n)} (hl : l ∈ isotropicLines n)
    {p q : PauliLabel n} (hp : p ∈ l) (hq : q ∈ l) (hn : p ≠ q) :
    l = {p,q,p+q} := by
  obtain ⟨b,_,_,_,rfl⟩ := w_thru hl hp
  simp only [mem_insert,mem_singleton,hn.symm, false_or] at hq
  rcases hq with rfl|rfl
  · rfl
  · rw [← add_assoc,w_twiceV,zero_add]
    ext x
    simp only [mem_insert, mem_singleton]
    exact or_congr Iff.rfl or_comm

lemma w_cases (x : WBit) : x = 0 ∨ x = 1 := by
  revert x
  decide +kernel
-- The low three bits encode X and the next three encode Z.
def wDigit (x r : ℕ) : ℕ := if x.testBit r then 1 else 0

def wDecode (x : ℕ) : WVec := fun i =>
  (↑(wDigit x i.val), ↑(wDigit x (i.val+3)))

def wIndex (x : WVec) : ℕ :=
  (x 0).1.val + 2*(x 1).1.val + 4*(x 2).1.val +
  8*(x 0).2.val + 16*(x 1).2.val + 32*(x 2).2.val

def wC {n : ℕ} (u v : PauliLabel n) : ZMod 4 :=
  ∑ j : Fin n, ((u j).2.val : ZMod 4) * ((v j).1.val : ZMod 4)

def wRaw {n : ℕ} (a b c : PauliLabel n) : WBit :=
  if wC a a + (wC b b + wC c c) + 2 * (wC a b + wC a c + wC b c) = 2 then 1 else 0

def wD (a : WBit) : ZMod 4 := 2 * (a.val : ZMod 4)

lemma w_Dadd (x y : WBit) : wD (x+y) = wD x + wD y := by
  revert x y
  decide +kernel

lemma w_Csymm {n : ℕ} {x y : PauliLabel n} (h : symplecticPair x y = 0) :
    2 * wC x y = 2 * wC y x := by
  have e : wD (symplecticPair x y) = 2 * wC y x - 2 * wC x y := by
    unfold symplecticPair wC
    generalize (univ : Finset (Fin n)) = s
    induction s using Finset.induction_on with
    | empty => simp [wD]
    | @insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi, sum_insert hi, w_Dadd, ih]
      have he : ∀ a b c d : WBit, wD (a*d+b*c) =
          2 * ((d.val : ZMod 4) * a.val) - 2 * ((b.val : ZMod 4) * c.val) := by
        decide +kernel
      rw [he]
      ring
  rw [h,show wD 0 = 0 from rfl] at e
  exact (sub_eq_zero.mp e.symm).symm

lemma w_perm {n : ℕ} {l m : List (PauliLabel n)} (h : l.Perm m)
    (hc : ∀ a ∈ l, ∀ b ∈ l, symplecticPair a b = 0) :
    2 * pauliCrossings l = 2 * pauliCrossings m := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    rw [pauliCrossings, pauliCrossings, mul_add, mul_add,
      ih (fun a ha b hb => hc a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)),
      (h.map _).sum_eq]
  | swap x y l =>
    have hxy := w_Csymm (hc x (by simp) y (by simp))
    simp only [pauliCrossings, List.map_cons, List.sum_cons]
    unfold wC at hxy
    linear_combination -hxy
  | trans h _ ih ij =>
    exact (ih hc).trans (ij fun a ha b hb => hc a (h.mem_iff.mpr ha) b (h.mem_iff.mpr hb))

lemma w_orth {n : ℕ} {l : Finset (PauliLabel n)} (hl : l ∈ isotropicLines n)
    {p q : PauliLabel n} (hp : p ∈ l) (hq : q ∈ l) : symplecticPair p q = 0 := by
  obtain ⟨b,_,_,h,rfl⟩ := w_thru hl hp
  simp only [mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl
  · exact w_self _
  · exact h
  · rw [w_add,w_self,h,add_zero]

lemma w_sign {n : ℕ} {a b : PauliLabel n} (ha : a ≠ 0) (hb : b ≠ 0)
    (hn : a ≠ b) (h : symplecticPair a b = 0) :
    pauliSign {a,b,a+b} = wRaw a b (a+b) := by
  have hl : ({a,b,a+b} : Finset _) ∈ isotropicLines n := w_mem.mpr ⟨a,b,ha,hb,hn,h,rfl⟩
  have h1 : a ∉ ({b,a+b} : Finset _) := by simp [hn,w_ab (a := a) hb]
  have h2 : b ∉ ({a+b} : Finset _) := by simp [w_ba (b := b) ha]
  have hp : ({a,b,a+b} : Finset _).toList.Perm [a,b,a+b] := by
    apply (List.perm_ext_iff_of_nodup (nodup_toList _) (by
      simp [hn, w_ab (a := a) hb, w_ba (b := b) ha])).mpr
    simp
  have e := w_perm hp (fun _ hx _ hy => w_orth hl (mem_toList.mp hx) (mem_toList.mp hy))
  have hh (x : PauliLabel n) : (∑ j : Fin n, ((x j).1.val : ZMod 4) * (x j).2.val) =
      wC x x := sum_congr rfl (fun _ _ => mul_comm _ _)
  unfold pauliSign wRaw
  rw [e, sum_insert h1, sum_insert h2, sum_singleton, hh, hh, hh]
  simp only [pauliCrossings, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, wC]
  rfl

-- Bit zero in a line mask records the violation of this reference assignment.
-- The other bits record the three points. Pairing with the assignment difference
-- and a fixed one in coordinate zero recovers every violation bit.
def wRef (x : WVec) : WBit := if (5606700107770384584 : ℕ).testBit (wIndex x) then 1 else 0

noncomputable def wMask (l : WLine) : ℕ :=
  l.fold (· ^^^ ·) (violationBit wRef l).val (fun x => 2 ^ wIndex x)

def wCoef (f : WVec → WBit) (i : ℕ) : WBit :=
  if i = 0 then 1 else f (wDecode i) + wRef (wDecode i)

def wDot (f : WVec → WBit) (m : ℕ) : WBit :=
  ∑ i ∈ range 64, if m.testBit i then wCoef f i else 0

lemma w_xor (f : WVec → WBit) (m n : ℕ) :
    wDot f (m ^^^ n) = wDot f m + wDot f n := by
  unfold wDot
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Nat.testBit_xor]
  cases m.testBit i <;> cases n.testBit i <;> simp [w_twice]

lemma w_pow (f : WVec → WBit) {i : ℕ} (hi : i < 64) :
    wDot f (2^i) = wCoef f i := by
  simp [wDot, Nat.testBit_two_pow, hi]

lemma w_one (f : WVec → WBit) : wDot f 1 = 1 := by
  simpa [wCoef] using w_pow f (i := 0) (by decide)

lemma w_val (f : WVec → WBit) (x : WBit) : wDot f x.val = x := by
  rcases w_cases x with rfl|rfl
  · simp [wDot]
  · exact w_one f

lemma w_dot_ref (m : ℕ) : (wDot wRef m).val = m % 2 := by
  have e : wDot wRef m = if m.testBit 0 then 1 else 0 := by
    unfold wDot
    rw [sum_eq_single 0]
    · simp [wCoef]
    · intro i _ hi
      simp [wCoef, hi, w_twice]
    · simp
  rw [e,Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one m with h|h <;> simp [h]
  rfl

lemma w_tri {n : ℕ} (f : PauliLabel n → WBit) {a b : PauliLabel n}
    (ha : a ≠ 0) (hb : b ≠ 0) (hn : a ≠ b) (h : symplecticPair a b = 0) :
    violationBit f {a,b,a+b} = wRaw a b (a+b) + f a + f b + f (a+b) := by
  have h1 : a ∉ ({b,a+b} : Finset _) := by simp [hn,w_ab (a := a) hb]
  have h2 : b ∉ ({a+b} : Finset _) := by simp [w_ba (b := b) ha]
  unfold violationBit
  rw [w_sign ha hb hn h, sum_insert h1, sum_insert h2, sum_singleton]
  ac_rfl

-- Check the coordinates and the phase using only natural number arithmetic.
def wNumber (x : ℕ) : ℕ :=
  wDigit x 0 + 2*wDigit x 1 + 4*wDigit x 2 +
  8*wDigit x 3 + 16*wDigit x 4 + 32*wDigit x 5

def wCross (i j : ℕ) : ℕ :=
  wDigit i 3 * wDigit j 0 + wDigit i 4 * wDigit j 1 + wDigit i 5 * wDigit j 2

def wPhase (i j k : ℕ) : ℕ :=
  wCross i i + (wCross j j + wCross k k) + 2 * (wCross i j + wCross i k + wCross j k)

def wMark (i : ℕ) := wDigit 5606700107770384584 i

def wFlag (i j k : ℕ) :=
  ((if wPhase i j k % 4 = 2 then 1 else 0) + wMark i + wMark j + wMark k) % 2

lemma w_digit_val (x r : ℕ) : (wDigit x r : WBit).val = wDigit x r := by
  unfold wDigit
  split <;> rfl

lemma w_idx (x : ℕ) : wIndex (wDecode x) = wNumber x := by
  simp only [wIndex,wDecode,w_digit_val]
  rfl

lemma w_digit_xor (x y r : ℕ) : (wDigit (x ^^^ y) r : WBit) =
    (wDigit x r : WBit) + wDigit y r := by
  unfold wDigit
  rw [Nat.testBit_xor]
  cases x.testBit r <;> cases y.testBit r <;> rfl

lemma w_decode_xor (x y : ℕ) : wDecode (x ^^^ y) = wDecode x + wDecode y := by
  funext i
  exact Prod.ext (w_digit_xor _ _ _) (w_digit_xor _ _ _)

lemma w_cross_nat (i j : ℕ) : wC (wDecode i) (wDecode j) = ↑(wCross i j) := by
  simp only [wC, Fin.sum_univ_three, wDecode, w_digit_val, wCross, Nat.cast_add,
    Nat.cast_mul]
  rfl

lemma w_comm_nat (i j : ℕ) : symplecticPair (wDecode i) (wDecode j) =
    ↑(wCross i j + wCross j i) := by
  simp only [symplecticPair, Fin.sum_univ_three, wDecode, wCross, Nat.cast_add,
    Nat.cast_mul]
  change (wDigit i 0 : WBit) * wDigit j 3 + (wDigit i 3 : WBit) * wDigit j 0 +
    ((wDigit i 1 : WBit) * wDigit j 4 + (wDigit i 4 : WBit) * wDigit j 1) +
    ((wDigit i 2 : WBit) * wDigit j 5 + (wDigit i 5 : WBit) * wDigit j 2) = _
  ring

lemma w_phase_nat (i j k : ℕ) : wRaw (wDecode i) (wDecode j) (wDecode k) =
    ↑(if wPhase i j k % 4 = 2 then (1 : ℕ) else 0) := by
  have he : (wPhase i j k : ZMod 4) = 2 ↔ wPhase i j k % 4 = 2 := by
    rw [← (ZMod.val_injective 4).eq_iff,ZMod.val_natCast]
    rfl
  unfold wRaw
  simp only [w_cross_nat]
  unfold wPhase at he ⊢
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at he
  simp only [he]
  split <;> rfl

lemma w_ref_nat {i : ℕ} (hi : wIndex (wDecode i) = i) :
    wRef (wDecode i) = ↑(wMark i) := by
  unfold wRef wMark wDigit
  rw [hi]
  split <;> rfl

lemma w_flag_nat {i j k : ℕ} (hi : wIndex (wDecode i) = i)
    (hj : wIndex (wDecode j) = j) (hk : wIndex (wDecode k) = k) :
    (wRaw (wDecode i) (wDecode j) (wDecode k) + wRef (wDecode i) +
      wRef (wDecode j) + wRef (wDecode k)).val = wFlag i j k := by
  rw [w_phase_nat, w_ref_nat hi, w_ref_nat hj, w_ref_nat hk, ← Nat.cast_add,
    ← Nat.cast_add, ← Nat.cast_add, ZMod.val_natCast]
  rfl

def wGood (p : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (i,j,k,m) := p
  decide (0 < i ∧ i < j ∧ j < k ∧ k < 64 ∧
    wNumber i = i ∧ wNumber j = j ∧ wNumber k = k ∧ k = i ^^^ j ∧
    (wCross i j + wCross j i) % 2 = 0 ∧
    (2^i ^^^ (2^j ^^^ (2^k ^^^ wFlag i j k))) = m)

def wLineOf (p : ℕ × ℕ × ℕ × ℕ) : WLine :=
  {wDecode p.1, wDecode p.2.1, wDecode p.2.2.1}

lemma w_good {p : ℕ × ℕ × ℕ × ℕ} (hp : wGood p = true) :
    wLineOf p ∈ isotropicLines 3 ∧ wMask (wLineOf p) = p.2.2.2 ∧
    ∀ f, violationBit f (wLineOf p) = wDot f p.2.2.2 := by
  rcases p with ⟨i,j,k,m⟩
  simp only [wGood, decide_eq_true_eq] at hp
  obtain ⟨hi,hj,hk,hu,ti,tj,tk,hxor,hmod,he⟩ := hp
  have ei := (w_idx i).trans ti
  have ej := (w_idx j).trans tj
  have ek := (w_idx k).trans tk
  have hc : wDecode k = wDecode i + wDecode j := by rw [hxor,w_decode_xor]
  have h : symplecticPair (wDecode i) (wDecode j) = 0 := by
    rw [w_comm_nat]
    apply ZMod.val_injective 2
    rw [ZMod.val_natCast,hmod]
    rfl
  rw [← w_flag_nat ei ej ek] at he
  have ha : wDecode i ≠ 0 := by
    intro h0
    rw [h0,show wIndex 0 = 0 from rfl] at ei
    omega
  have hb : wDecode j ≠ 0 := by
    intro h0
    rw [h0,show wIndex 0 = 0 from rfl] at ej
    omega
  have hn : wDecode i ≠ wDecode j := by
    intro h0
    rw [h0,ej] at ei
    omega
  simp only [wLineOf]
  constructor
  · rw [w_mem]
    exact ⟨wDecode i, wDecode j, ha,hb,hn,h,by rw [hc]⟩
  constructor
  · rw [hc]
    have h1 : wDecode i ∉ ({wDecode j,wDecode i+wDecode j} : WLine) := by
      simp [hn, w_ab (a := wDecode i) hb]
    have h2 : wDecode j ∉ ({wDecode i+wDecode j} : WLine) := by
      simp [w_ba (b := wDecode j) ha]
    unfold wMask
    rw [fold_insert h1, fold_insert h2, fold_singleton, w_tri wRef ha hb hn h,
      ← hc, ei, ej, ek]
    exact he
  · intro f
    rw [hc, w_tri f ha hb hn h, ← hc, ← he, w_xor,w_xor,w_xor,w_val,
      w_pow f (i := i) (by omega), w_pow f (i := j) (by omega), w_pow f hu]
    simp only [wCoef, ite_eq_right (show i ≠ 0 by omega), ite_eq_right (show j ≠ 0 by omega),
      ite_eq_right (show k ≠ 0 by omega)]
    generalize wRaw _ _ _ = d
    have q (x y z u v w d : WBit) :
        d+x+y+z = (x+u)+((y+v)+((z+w)+(d+u+v+w))) := by
      calc
        _ = d+x+y+z+(u+u)+(v+v)+(w+w) := by rw [w_twice,w_twice,w_twice]; simp
        _ = _ := by ac_rfl
    exact q _ _ _ _ _ _ _

-- In each of the ten groups of six, all point bits cancel and the low bit remains.
-- Each of the fifteen positions occurs four times, so at least three must be violated.
def wBlockOK : List ℕ → Bool
  | [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] => decide (
      x0 ^^^ x1 ^^^ x3 ^^^ x5 ^^^ x7 ^^^ x11 = 1 ∧
      x0 ^^^ x1 ^^^ x4 ^^^ x6 ^^^ x9 ^^^ x13 = 1 ∧
      x0 ^^^ x2 ^^^ x3 ^^^ x6 ^^^ x8 ^^^ x12 = 1 ∧
      x0 ^^^ x2 ^^^ x4 ^^^ x5 ^^^ x10 ^^^ x14 = 1 ∧
      x1 ^^^ x2 ^^^ x7 ^^^ x8 ^^^ x13 ^^^ x14 = 1 ∧
      x1 ^^^ x2 ^^^ x9 ^^^ x10 ^^^ x11 ^^^ x12 = 1 ∧
      x3 ^^^ x4 ^^^ x7 ^^^ x9 ^^^ x12 ^^^ x14 = 1 ∧
      x3 ^^^ x4 ^^^ x8 ^^^ x10 ^^^ x11 ^^^ x13 = 1 ∧
      x5 ^^^ x6 ^^^ x7 ^^^ x8 ^^^ x9 ^^^ x10 = 1 ∧
      x5 ^^^ x6 ^^^ x11 ^^^ x12 ^^^ x13 ^^^ x14 = 1)
  | _ => false

def wCost (f : WVec → WBit) (x : ℕ) := (wDot f x).val

lemma w_six (f : WVec → WBit) {a b c d e g : ℕ}
    (h : a ^^^ b ^^^ c ^^^ d ^^^ e ^^^ g = 1) :
    1 ≤ wCost f a + wCost f b + wCost f c + wCost f d + wCost f e + wCost f g := by
  have t := congrArg (wDot f) h
  simp only [w_xor,w_one] at t
  by_contra! he
  unfold wCost at he
  have hz (m : ℕ) (hm : (wDot f m).val = 0) : wDot f m = 0 :=
    ZMod.val_injective 2 hm
  rw [hz a (by omega),hz b (by omega),hz c (by omega),hz d (by omega),
    hz e (by omega),hz g (by omega)] at t
  exact absurd t (by decide)

lemma w_block (f : WVec → WBit) {l : List ℕ} (hl : wBlockOK l = true) :
    3 ≤ (l.map (wCost f)).sum := by
  unfold wBlockOK at hl
  split at hl
  · rw [decide_eq_true_eq] at hl
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hl
    have t0 := w_six f h0
    have t1 := w_six f h1
    have t2 := w_six f h2
    have t3 := w_six f h3
    have t4 := w_six f h4
    have t5 := w_six f h5
    have t6 := w_six f h6
    have t7 := w_six f h7
    have t8 := w_six f h8
    have t9 := w_six f h9
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  · contradiction

@[irreducible] def wBase : Finset WLine := isotropicLines 3

lemma w_base_eq : wBase = isotropicLines 3 := by unfold wBase; rfl

lemma w_base_card {l : WLine} (h : l ∈ wBase) : l.card = 3 := by
  have e := @w_line_card 3 l
  rw [← w_base_eq] at e
  exact e h

lemma w_base_two {l : WLine} (h : l ∈ wBase) {p q : WVec}
    (hp : p ∈ l) (hq : q ∈ l) (hn : p ≠ q) : l = {p,q,p+q} := by
  have e := @w_two 3 l
  rw [← w_base_eq] at e
  exact e h hp hq hn

lemma w_base_pt {l : WLine} (h : l ∈ wBase) {p : WVec} (hp : p ∈ l) : p ≠ 0 := by
  have e := @w_line_pt 3 l
  rw [← w_base_eq] at e
  exact e h hp

lemma w_base_orth {l : WLine} (h : l ∈ wBase) {p q : WVec}
    (hp : p ∈ l) (hq : q ∈ l) : symplecticPair p q = 0 := by
  have e := @w_orth 3 l
  rw [← w_base_eq] at e
  exact e h hp hq

lemma w_base_h {H : Finset WLine} (h : classicalHexagon H) : H ⊆ wBase := by
  rw [w_base_eq]
  exact h.1

lemma w_left (x y z : WVec) :
    symplecticPair (x+y) z = symplecticPair x z + symplecticPair y z := by
  rw [w_symm,w_add,w_symm z x,w_symm z y]

lemma w_scalar (c : WBit) (x y : WVec) :
    symplecticPair x (c • y) = c • symplecticPair x y := by
  rcases w_cases c with rfl|rfl
  · simp [symplecticPair]
  · simp

def wForm : LinearMap.BilinForm WBit WVec :=
  LinearMap.mk₂ WBit symplecticPair w_left
    (fun c x y => by rw [w_symm,w_scalar,w_symm]) w_add w_scalar

lemma w_separates (x : WVec) (h : ∀ y, symplecticPair x y = 0) : x = 0 := by
  funext i
  have e (a b : WBit) : (x i).1 * b + (x i).2 * a = 0 := by
    have t := h (fun j => if j = i then (a,b) else 0)
    unfold symplecticPair at t
    rw [sum_eq_single i] at t
    · simpa using t
    · intro j _ hj
      simp [hj]
    · simp
  exact Prod.ext (by simpa using e 0 1) (by simpa using e 1 0)

lemma w_dim (U : Submodule WBit WVec) :
    Module.finrank WBit U + Module.finrank WBit (wForm.orthogonal U) = 6 := by
  have hr : wForm.IsRefl := fun x y h => (w_symm y x).trans h
  have hn : wForm.Nondegenerate :=
    ⟨w_separates,fun x h => w_separates x (fun y => (w_symm x y).trans (h y))⟩
  have e := LinearMap.BilinForm.finrank_add_finrank_orthogonal hr U
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot hn,inf_bot_eq,
    finrank_bot,add_zero] at e
  rw [e]
  simp [WVec,PauliLabel,Module.finrank_pi_fintype,Module.finrank_prod]

lemma w_card_V : Fintype.card WVec = 64 := by
  simp [WVec,PauliLabel]

lemma w_points : (pauliPoints 3).card = 63 := by
  rw [pauliPoints,card_erase_of_mem (mem_univ _),card_univ,w_card_V]

lemma w_sub_size {s : Finset WVec} {U : Submodule WBit WVec}
    (h : ∀ x ∈ s, x ∈ U) {d : ℕ} (hd : Module.finrank WBit U ≤ d) :
    s.card ≤ 2^d := by
  classical
  let _ : Fintype U := Fintype.ofFinite _
  have e : s.card ≤ Fintype.card U := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun x : s => (⟨x.val,h x.val x.property⟩ : U))
      (fun _ _ eq => Subtype.ext (congrArg (fun z : U => z.val) eq))
  rw [Module.card_eq_pow_finrank (K := WBit), ZMod.card] at e
  exact e.trans (Nat.pow_le_pow_right (by decide) hd)

def wStar (H : Finset WLine) (p : WVec) := H.filter fun l => p ∈ l

def wNbr (H : Finset WLine) (p : WVec) :=
  (wStar H p).biUnion fun l => l.erase p

lemma w_star_size {H : Finset WLine} (h : H ⊆ wBase) (p : WVec) :
    (wNbr H p).card = (wStar H p).card * 2 := by
  unfold wNbr
  rw [card_biUnion]
  · have e : ∀ l ∈ wStar H p, (l.erase p).card = 2 := by
      intro l hl
      obtain ⟨a,b⟩ := mem_filter.mp hl
      rw [card_erase_of_mem b,w_base_card (@h l a)]
    rw [sum_congr rfl e,sum_const,smul_eq_mul]
  · intro l hl m hm hne
    obtain ⟨a,b⟩ := mem_filter.mp hl
    obtain ⟨c,d⟩ := mem_filter.mp hm
    apply disjoint_left.mpr
    intro q hq hq'
    obtain ⟨hn,h1⟩ := mem_erase.mp hq
    exact hne ((w_base_two (@h l a) b h1 hn.symm).trans
      (w_base_two (@h m c) d (mem_erase.mp hq').2 hn.symm).symm)

lemma w_nbr {H : Finset WLine} (h : H ⊆ wBase)
    {p x : WVec} (hx : x ∈ wNbr H p) :
    x ≠ 0 ∧ symplecticPair p x = 0 ∧ ∃ l ∈ H, p ∈ l ∧ x ∈ l := by
  obtain ⟨l,hl,he⟩ := mem_biUnion.mp hx
  obtain ⟨a,b⟩ := mem_filter.mp hl
  have hm := (mem_erase.mp he).2
  exact ⟨w_base_pt (@h l a) hm,w_base_orth (@h l a) b hm,l,a,b,hm⟩

lemma w_size_limit {H : Finset WLine} (h : H ⊆ wBase)
    (p : WVec) (U : Submodule WBit WVec) (hu : ∀ x ∈ wNbr H p, x ∈ U)
    {d : ℕ} (hd : Module.finrank WBit U ≤ d) :
    (wStar H p).card * 2 + 1 ≤ 2^d := by
  have t : (insert 0 (wNbr H p)).card ≤ 2^d := by
    apply w_sub_size (U := U) _ hd
    intro x hx
    rcases mem_insert.mp hx with rfl|he
    · exact U.zero_mem
    · exact hu _ he
  have hn : 0 ∉ wNbr H p := fun hh => (w_nbr h hh).1 rfl
  rwa [card_insert_of_notMem hn,w_star_size h] at t

lemma w_full_star (p : WVec) (hp : p ∈ pauliPoints 3) :
    (wStar (wBase) p).card ≤ 15 := by
  let U := Submodule.span WBit ({p} : Set WVec)
  have hd : Module.finrank WBit (wForm.orthogonal U) ≤ 5 := by
    have hh := w_dim U
    have hn : Module.finrank WBit U ≠ 0 := by
      intro he
      have hm : p ∈ U := Submodule.subset_span (Set.mem_singleton _)
      rw [Submodule.finrank_eq_zero.mp he,Submodule.mem_bot] at hm
      exact (mem_erase.mp hp).1 hm
    omega
  have he := w_size_limit (Subset.refl (wBase)) p _ (fun x hx => by
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    have e : U ≤ LinearMap.ker (wForm x) := by
      apply Submodule.span_le.mpr
      intro z hz
      have hz' : z = p := hz
      subst z
      exact (w_symm _ _).trans (w_nbr (H := wBase) (p := p) (x := x) (Subset.refl (wBase)) hx).2.1
    exact (w_symm _ _).trans (e hy)) hd
  omega

-- The span of the neighbors is totally isotropic and has dimension at most three.
lemma w_planar {H : Finset WLine} (h : classicalHexagon H) (p : WVec) :
    (wStar H p).card ≤ 3 := by
  let U := Submodule.span WBit (↑(wNbr H p) : Set WVec)
  have ho : U ≤ wForm.orthogonal U := by
    apply Submodule.span_le.mpr
    intro x hx
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    have e : U ≤ LinearMap.ker (wForm x) := by
      apply Submodule.span_le.mpr
      intro z hz
      obtain ⟨l,hl,hp,ha⟩ := (w_nbr (w_base_h h) hx).2.2
      obtain ⟨m,hm,hq,hb⟩ := (w_nbr (w_base_h h) hz).2.2
      exact h.2.2 p l hl m hm hp hq x ha z hb
    exact (w_symm y x).trans (e hy)
  have hd : Module.finrank WBit U ≤ 3 := by
    have := Submodule.finrank_mono ho
    have := w_dim U
    omega
  have := w_size_limit (w_base_h h) p U (fun _ hx => Submodule.subset_span hx) hd
  omega

lemma w_inc (H : Finset WLine) (h : H ⊆ wBase) :
    (∑ p ∈ pauliPoints 3, (wStar H p).card) = H.card * 3 := by
  have eq (p : WVec) : (wStar H p).card = ∑ l ∈ H, if p ∈ l then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]; rfl
  simp only [eq]
  rw [sum_comm]
  have he (l : WLine) (hl : l ∈ H) :
      (∑ p ∈ pauliPoints 3, if p ∈ l then 1 else 0 : ℕ) = 3 := by
    rw [sum_boole,Nat.cast_id]
    have eq : (pauliPoints 3).filter (fun p => p ∈ l) = l := by
      ext p
      rw [mem_filter]
      exact and_iff_right_of_imp fun hp => mem_erase.mpr ⟨w_base_pt (@h l hl) hp,mem_univ _⟩
    rw [eq,w_base_card (@h l hl)]
  rw [sum_congr rfl he,sum_const,smul_eq_mul]

lemma w_upper : wBase.card ≤ 315 := by
  have h := sum_le_sum w_full_star
  rw [w_inc _ (Subset.refl _), sum_const,smul_eq_mul,w_points] at h
  omega

lemma w_sum_viol {n : ℕ} (D : Finset (Finset (PauliLabel n))) (f : PauliLabel n → WBit) :
    (violatedContexts D f).card = ∑ l ∈ D, (violationBit f l).val := by
  unfold violatedContexts
  have e (l : Finset (PauliLabel n)) : (violationBit f l).val =
      if violationBit f l = 1 then 1 else 0 := by
    rcases w_cases (violationBit f l) with h|h <;> rw [h] <;> decide
  simp only [e,sum_boole,Nat.cast_id]

-- The table consists of pages of fifteen 64-bit masks, least significant first.
@[irreducible] def wBook : List ℕ :=
  [0x0000000000004411000000000000414000000000000028410000000000002210000000000000144000000000000011110000000000000a04000000000000050400000000000000c200000000000000a50000000000000098000000000000006800000000000000550000000000000032000000000000000f,
   0x00000000008800100000000000840020000000000048002000000000004400100000000000300002000000000022001000000000002100200000000000120020000000000011001000000000000c00020000000000030002000000000000a004000000000000881000000000000082410000000000005004,
   0x000000000802040100000000060000080000000004401001000000000420800000000000040401000000000004020800000000000280400100000000021020000000000002080400000000000201020000000000018080000000000001101000000000000108080000000000010101010000000000c00002,
   0x000000002200001000000000208004000000000020100200000000002008400100000000200120000000000018000080000000001100001000000000108008000000000010100101000000001008800000000000100110000000000009000008000000000840200000000000082040000000000008040200,
   0x000000009000000800000000880000100000000081000080000000008040020000000000802004010000000080042000000000008002400000000000600000080000000044000010000000004200008000000000404001000000000040200800000000004004100100000000400280000000000024000080,
   0x000001200000200000000104000004000000010100000100000000c000000002000000a00000000400000090000000090000006000000009000000500000000400000030000000020000000c000000030000000a000000040000000900000008000000060000000800000005000000040000000300000003,
   0x00000a000000000400000880000010000000082000004000000008040000020000000801000008000000050000000004000004800000200000000420000080000000040400000100000004010000040000000280000040000000022000001000000002040000080000000201000002000000018000008000,
   0x000040100000040000004008000020000000400200008000000024000000008000002100000000210000204000000800000020100000020000002008000040000000200200001000000018000000008100001200000000200000104000000400000010100000010000001008000080000000100200002000,
   0x00010080008000000001004000400000000100020002000000010001000100010000a000000000040000840000000021000081000000008000008040000002000000801000000800000080080000100000008002000040000000500000000004000048000000002000004200000000810000404000000100,
   0x000400020008000100040001000400000003000000000002000220001000000000021000200000000002080004000001000204000800000000020080004000000002004000800000000200020001000000020001000200010001800080000000000140004000000000010200020000010001010001000000,
   0x000c00000000000200082000400000000008100080000001000808000100000000080400020000000008008000100000000800400020000000080002000400010008000100080000000480002000000000044000100000010004020008000000000401000400000000040080002000000004004000100000,
   0x002001002000000000200020000100000020001000020000002000080040000100200004008000000018000000000080001400000000004000102000020000000010100001000001001008008000000000100400400000000010002000020000001000100001000000100008008000010010000400400000,
   0x004100000000004000402000080000000040100004000000004008002000000100400400100000000040002000080000004000100004000000400008002000000040000400100001003000000000000200280000000000400024000000000080002080000400000000204000080000010020020010000000,
   0x01000020200000010100000808000000010000010100000000c000000000000200820000000000400081000000000080008080000100000000804000020000000080020040000001008001008000000000800020000400000080001000080000008000080010000000800004002000010042000000000080,
   0x020004000008000002000200000100000200004080000001020000201000000002000008040000000200000102000000014000000000400001200000000020010108000000000800010100000000010001004000004000000100200000200000010008000008000001000100000100010100004040000000,
   0x040200000000080104004000001000000400200000800001040008000002000004000100000400000400004010000001040000208000000004000008020000000400000104000000024000000000800002200000000010000208000000000400020100000000020102008000004000010200100000200000,
   0x081000000000800108040000000002000802000000000400080080000010000008001000008000000800040000020001080002000004000008000040200000000800002040000001080000080100000008000001080000000600000000000008048000000000200004100000000040000404000000000100,
   0x120000000000002010800000000008011010000000000100100400000000400010020000000020001000800000080001100010000001000010000400004000001000020000200000100000800800000010000010010000011000000440000000100000022000000009000000000000080880000000001000,
   0x280000000000004021000000000000202080000000000400201000000000020020040000000080012002000000001000200040000008000020002000000100002000080000400000200001000020000120000080040000012000001002000000200000048000000020000002100000001400000000000040,
   0x600000000000000848000000000000204100000000000040404000000000010040200000000008004008000000002001400100000000400040008000000200004000100000040000400004000010000140000200008000004000008002000001400000100400000040000004100000004000000280000000,
   0x900000000000000884000000000000208200000000000040804000000000020180200000000004008008000000001000800100000000800080004000000200008000200000040001800008000010000080000100008000008000008001000000800000100800000180000004200000008000000240000000]

def wRead (i : ℕ) : ℕ :=
  ((wBook[i / 15]?.getD 0) >>> (64 * (i % 15))) % 18446744073709551616

def wSucc (i : ℕ) : Prop := i + 1 < 315 → wRead i < wRead (i+1)

def wTest : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | i, (a,b,c)::t => wGood (a,b,c,wRead i) &&
      (decide (i+1 < 315 → wRead i < wRead (i+1)) && wTest (i+1) t)

def wTotal : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, n+1 => wRead i % 2 + wTotal (i+1) n

def wChunk (i n c : ℕ) : Prop :=
  (∀ j, i ≤ j → j < i+n → wSucc j ∧ ∃ a b d, wGood (a,b,d,wRead j) = true) ∧
  (∑ j ∈ range n, wRead (i+j) % 2) = c

lemma w_chunk (i n c : ℕ) (t : List (ℕ × ℕ × ℕ))
    (h : wTest i t = true ∧ t.length = n ∧ wTotal i n = c) : wChunk i n c := by
  obtain ⟨h,rfl,rfl⟩ := h
  induction t generalizing i with
  | nil =>
    simp [wChunk,wTotal]
    intro j hj hj'
    exact (Nat.not_lt_of_ge hj hj').elim
  | cons a t ih =>
    rcases a with ⟨a,b,d⟩
    rw [wTest,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hs,he⟩ := ih (i+1) h.2.2
    constructor
    · intro j hj hj'
      rw [List.length_cons] at hj'
      by_cases e : j = i
      · subst j
        exact ⟨h.2.1,a,b,d,h.1⟩
      exact hs j (by omega) (by omega)
    · rw [List.length_cons,wTotal,sum_range_succ',← he]
      simp only [Nat.add_zero,add_assoc,add_comm 1,add_comm (wRead i % 2)]

lemma w_join {i n m c d : ℕ} (h : wChunk i n c) (k : wChunk (i+n) m d) :
    wChunk i (n+m) (c+d) := by
  constructor
  · intro j hj hj'
    by_cases he : j < i+n
    · exact h.1 j hj he
    · exact k.1 j (by omega) (by omega)
  · rw [sum_range_add,h.2,← k.2]
    simp only [add_assoc]

-- Store each count together with the certificate for its five rows.
def w_batch_0 : {c : ℕ // wChunk 0 5 c} :=
  ⟨2, w_chunk _ _ _ [(1,2,3), (1,4,5), (2,4,6), (3,5,6), (3,4,7)] (by decide +kernel)⟩

def w_batch_5 : {c : ℕ // wChunk 5 5 c} :=
  ⟨2, w_chunk _ _ _ [(2,5,7), (1,6,7), (2,8,10), (2,9,11), (4,8,12)] (by decide +kernel)⟩

def w_batch_10 : {c : ℕ // wChunk 10 5 c} :=
  ⟨2, w_chunk _ _ _ [(6,10,12), (4,9,13), (6,11,13), (6,8,14), (4,10,14)] (by decide +kernel)⟩

def w_batch_15 : {c : ℕ // wChunk 15 5 c} :=
  ⟨1, w_chunk _ _ _ [(2,12,14), (6,9,15), (4,11,15), (2,13,15), (1,16,17)] (by decide +kernel)⟩

def w_batch_20 : {c : ℕ // wChunk 20 5 c} :=
  ⟨0, w_chunk _ _ _ [(1,18,19), (4,16,20), (5,17,20), (5,16,21), (4,17,21)] (by decide +kernel)⟩

def w_batch_25 : {c : ℕ // wChunk 25 5 c} :=
  ⟨0, w_chunk _ _ _ [(1,20,21), (4,18,22), (5,19,22), (5,18,23), (4,19,23)] (by decide +kernel)⟩

def w_batch_30 : {c : ℕ // wChunk 30 5 c} :=
  ⟨1, w_chunk _ _ _ [(1,22,23), (8,16,24), (11,19,24), (12,20,24), (15,23,24)] (by decide +kernel)⟩

def w_batch_35 : {c : ℕ // wChunk 35 5 c} :=
  ⟨1, w_chunk _ _ _ [(9,16,25), (10,19,25), (13,20,25), (14,23,25), (11,17,26)] (by decide +kernel)⟩

def w_batch_40 : {c : ℕ // wChunk 40 5 c} :=
  ⟨2, w_chunk _ _ _ [(8,18,26), (15,21,26), (12,22,26), (3,25,26), (10,17,27)] (by decide +kernel)⟩

def w_batch_45 : {c : ℕ // wChunk 45 5 c} :=
  ⟨0, w_chunk _ _ _ [(9,18,27), (14,21,27), (13,22,27), (3,24,27), (12,16,28)] (by decide +kernel)⟩

def w_batch_50 : {c : ℕ // wChunk 50 5 c} :=
  ⟨1, w_chunk _ _ _ [(15,19,28), (8,20,28), (11,23,28), (4,24,28), (7,27,28)] (by decide +kernel)⟩

def w_batch_55 : {c : ℕ // wChunk 55 5 c} :=
  ⟨1, w_chunk _ _ _ [(13,16,29), (14,19,29), (9,20,29), (10,23,29), (4,25,29)] (by decide +kernel)⟩

def w_batch_60 : {c : ℕ // wChunk 60 5 c} :=
  ⟨1, w_chunk _ _ _ [(7,26,29), (15,17,30), (12,18,30), (11,21,30), (8,22,30)] (by decide +kernel)⟩

def w_batch_65 : {c : ℕ // wChunk 65 5 c} :=
  ⟨0, w_chunk _ _ _ [(7,25,30), (4,26,30), (3,29,30), (14,17,31), (13,18,31)] (by decide +kernel)⟩

def w_batch_70 : {c : ℕ // wChunk 70 5 c} :=
  ⟨1, w_chunk _ _ _ [(10,21,31), (9,22,31), (7,24,31), (4,27,31), (3,28,31)] (by decide +kernel)⟩

def w_batch_75 : {c : ℕ // wChunk 75 5 c} :=
  ⟨1, w_chunk _ _ _ [(1,32,33), (2,32,34), (3,33,34), (3,32,35), (2,33,35)] (by decide +kernel)⟩

def w_batch_80 : {c : ℕ // wChunk 80 5 c} :=
  ⟨3, w_chunk _ _ _ [(1,34,35), (1,36,37), (2,36,38), (3,37,38), (3,36,39)] (by decide +kernel)⟩

def w_batch_85 : {c : ℕ // wChunk 85 5 c} :=
  ⟨0, w_chunk _ _ _ [(2,37,39), (1,38,39), (8,32,40), (10,34,40), (13,37,40)] (by decide +kernel)⟩

def w_batch_90 : {c : ℕ // wChunk 90 5 c} :=
  ⟨0, w_chunk _ _ _ [(15,39,40), (9,32,41), (11,34,41), (12,37,41), (14,39,41)] (by decide +kernel)⟩

def w_batch_95 : {c : ℕ // wChunk 95 5 c} :=
  ⟨0, w_chunk _ _ _ [(10,32,42), (8,34,42), (15,37,42), (13,39,42), (2,40,42)] (by decide +kernel)⟩

def w_batch_100 : {c : ℕ // wChunk 100 5 c} :=
  ⟨0, w_chunk _ _ _ [(11,32,43), (9,34,43), (14,37,43), (12,39,43), (2,41,43)] (by decide +kernel)⟩

def w_batch_105 : {c : ℕ // wChunk 105 5 c} :=
  ⟨0, w_chunk _ _ _ [(13,33,44), (15,35,44), (8,36,44), (10,38,44), (5,41,44)] (by decide +kernel)⟩

def w_batch_110 : {c : ℕ // wChunk 110 5 c} :=
  ⟨1, w_chunk _ _ _ [(7,43,44), (12,33,45), (14,35,45), (9,36,45), (11,38,45)] (by decide +kernel)⟩

def w_batch_115 : {c : ℕ // wChunk 115 5 c} :=
  ⟨1, w_chunk _ _ _ [(5,40,45), (7,42,45), (15,33,46), (13,35,46), (10,36,46)] (by decide +kernel)⟩

def w_batch_120 : {c : ℕ // wChunk 120 5 c} :=
  ⟨1, w_chunk _ _ _ [(8,38,46), (7,41,46), (5,43,46), (2,44,46), (14,33,47)] (by decide +kernel)⟩

def w_batch_125 : {c : ℕ // wChunk 125 5 c} :=
  ⟨1, w_chunk _ _ _ [(12,35,47), (11,36,47), (9,38,47), (7,40,47), (5,42,47)] (by decide +kernel)⟩

def w_batch_130 : {c : ℕ // wChunk 130 5 c} :=
  ⟨1, w_chunk _ _ _ [(2,45,47), (16,32,48), (17,33,48), (22,38,48), (23,39,48)] (by decide +kernel)⟩

def w_batch_135 : {c : ℕ // wChunk 135 5 c} :=
  ⟨2, w_chunk _ _ _ [(24,40,48), (25,41,48), (30,46,48), (31,47,48), (17,32,49)] (by decide +kernel)⟩

def w_batch_140 : {c : ℕ // wChunk 140 5 c} :=
  ⟨1, w_chunk _ _ _ [(16,33,49), (23,38,49), (22,39,49), (27,42,49), (26,43,49)] (by decide +kernel)⟩

def w_batch_145 : {c : ℕ // wChunk 145 5 c} :=
  ⟨1, w_chunk _ _ _ [(29,44,49), (28,45,49), (1,48,49), (18,32,50), (19,33,50)] (by decide +kernel)⟩

def w_batch_150 : {c : ℕ // wChunk 150 5 c} :=
  ⟨1, w_chunk _ _ _ [(20,38,50), (21,39,50), (26,40,50), (27,41,50), (28,46,50)] (by decide +kernel)⟩

def w_batch_155 : {c : ℕ // wChunk 155 5 c} :=
  ⟨1, w_chunk _ _ _ [(29,47,50), (19,32,51), (18,33,51), (21,38,51), (20,39,51)] (by decide +kernel)⟩

def w_batch_160 : {c : ℕ // wChunk 160 5 c} :=
  ⟨1, w_chunk _ _ _ [(25,42,51), (24,43,51), (31,44,51), (30,45,51), (1,50,51)] (by decide +kernel)⟩

def w_batch_165 : {c : ℕ // wChunk 165 5 c} :=
  ⟨1, w_chunk _ _ _ [(22,34,52), (23,35,52), (16,36,52), (17,37,52), (30,42,52)] (by decide +kernel)⟩

def w_batch_170 : {c : ℕ // wChunk 170 5 c} :=
  ⟨1, w_chunk _ _ _ [(31,43,52), (24,44,52), (25,45,52), (6,50,52), (7,51,52)] (by decide +kernel)⟩

def w_batch_175 : {c : ℕ // wChunk 175 5 c} :=
  ⟨1, w_chunk _ _ _ [(23,34,53), (22,35,53), (17,36,53), (16,37,53), (29,40,53)] (by decide +kernel)⟩

def w_batch_180 : {c : ℕ // wChunk 180 5 c} :=
  ⟨1, w_chunk _ _ _ [(28,41,53), (27,46,53), (26,47,53), (7,50,53), (6,51,53)] (by decide +kernel)⟩

def w_batch_185 : {c : ℕ // wChunk 185 5 c} :=
  ⟨1, w_chunk _ _ _ [(1,52,53), (20,34,54), (21,35,54), (18,36,54), (19,37,54)] (by decide +kernel)⟩

def w_batch_190 : {c : ℕ // wChunk 190 5 c} :=
  ⟨1, w_chunk _ _ _ [(28,42,54), (29,43,54), (26,44,54), (27,45,54), (6,48,54)] (by decide +kernel)⟩

def w_batch_195 : {c : ℕ // wChunk 195 5 c} :=
  ⟨1, w_chunk _ _ _ [(7,49,54), (21,34,55), (20,35,55), (19,36,55), (18,37,55)] (by decide +kernel)⟩

def w_batch_200 : {c : ℕ // wChunk 200 5 c} :=
  ⟨1, w_chunk _ _ _ [(31,40,55), (30,41,55), (25,46,55), (24,47,55), (7,48,55)] (by decide +kernel)⟩

def w_batch_205 : {c : ℕ // wChunk 205 5 c} :=
  ⟨1, w_chunk _ _ _ [(6,49,55), (1,54,55), (24,32,56), (27,35,56), (29,37,56)] (by decide +kernel)⟩

def w_batch_210 : {c : ℕ // wChunk 210 5 c} :=
  ⟨1, w_chunk _ _ _ [(30,38,56), (16,40,56), (19,43,56), (21,45,56), (22,46,56)] (by decide +kernel)⟩

def w_batch_215 : {c : ℕ // wChunk 215 5 c} :=
  ⟨1, w_chunk _ _ _ [(8,48,56), (11,51,56), (13,53,56), (14,54,56), (25,32,57)] (by decide +kernel)⟩

def w_batch_220 : {c : ℕ // wChunk 220 5 c} :=
  ⟨1, w_chunk _ _ _ [(26,35,57), (28,37,57), (31,38,57), (16,41,57), (19,42,57)] (by decide +kernel)⟩

def w_batch_225 : {c : ℕ // wChunk 225 5 c} :=
  ⟨2, w_chunk _ _ _ [(21,44,57), (22,47,57), (9,48,57), (10,51,57), (12,53,57)] (by decide +kernel)⟩

def w_batch_230 : {c : ℕ // wChunk 230 5 c} :=
  ⟨1, w_chunk _ _ _ [(15,54,57), (26,32,58), (25,35,58), (31,37,58), (28,38,58)] (by decide +kernel)⟩

def w_batch_235 : {c : ℕ // wChunk 235 5 c} :=
  ⟨2, w_chunk _ _ _ [(18,40,58), (17,43,58), (23,45,58), (20,46,58), (11,49,58)] (by decide +kernel)⟩

def w_batch_240 : {c : ℕ // wChunk 240 5 c} :=
  ⟨0, w_chunk _ _ _ [(8,50,58), (14,52,58), (13,55,58), (3,57,58), (27,32,59)] (by decide +kernel)⟩

def w_batch_245 : {c : ℕ // wChunk 245 5 c} :=
  ⟨2, w_chunk _ _ _ [(24,35,59), (30,37,59), (29,38,59), (18,41,59), (17,42,59)] (by decide +kernel)⟩

def w_batch_250 : {c : ℕ // wChunk 250 5 c} :=
  ⟨1, w_chunk _ _ _ [(23,44,59), (20,47,59), (10,49,59), (9,50,59), (15,52,59)] (by decide +kernel)⟩

def w_batch_255 : {c : ℕ // wChunk 255 5 c} :=
  ⟨1, w_chunk _ _ _ [(12,55,59), (3,56,59), (29,33,60), (30,34,60), (24,36,60)] (by decide +kernel)⟩

def w_batch_260 : {c : ℕ // wChunk 260 5 c} :=
  ⟨1, w_chunk _ _ _ [(27,39,60), (21,41,60), (22,42,60), (16,44,60), (19,47,60)] (by decide +kernel)⟩

def w_batch_265 : {c : ℕ // wChunk 265 5 c} :=
  ⟨1, w_chunk _ _ _ [(13,49,60), (14,50,60), (8,52,60), (11,55,60), (5,57,60)] (by decide +kernel)⟩

def w_batch_270 : {c : ℕ // wChunk 270 5 c} :=
  ⟨1, w_chunk _ _ _ [(6,58,60), (28,33,61), (31,34,61), (25,36,61), (26,39,61)] (by decide +kernel)⟩

def w_batch_275 : {c : ℕ // wChunk 275 5 c} :=
  ⟨1, w_chunk _ _ _ [(21,40,61), (22,43,61), (16,45,61), (19,46,61), (12,49,61)] (by decide +kernel)⟩

def w_batch_280 : {c : ℕ // wChunk 280 5 c} :=
  ⟨1, w_chunk _ _ _ [(15,50,61), (9,52,61), (10,55,61), (5,56,61), (6,59,61)] (by decide +kernel)⟩

def w_batch_285 : {c : ℕ // wChunk 285 5 c} :=
  ⟨1, w_chunk _ _ _ [(31,33,62), (28,34,62), (26,36,62), (25,39,62), (23,41,62)] (by decide +kernel)⟩

def w_batch_290 : {c : ℕ // wChunk 290 5 c} :=
  ⟨2, w_chunk _ _ _ [(20,42,62), (18,44,62), (17,47,62), (14,48,62), (13,51,62)] (by decide +kernel)⟩

def w_batch_295 : {c : ℕ // wChunk 295 5 c} :=
  ⟨0, w_chunk _ _ _ [(11,53,62), (8,54,62), (6,56,62), (5,59,62), (3,61,62)] (by decide +kernel)⟩

def w_batch_300 : {c : ℕ // wChunk 300 5 c} :=
  ⟨1, w_chunk _ _ _ [(30,33,63), (29,34,63), (27,36,63), (24,39,63), (23,40,63)] (by decide +kernel)⟩

def w_batch_305 : {c : ℕ // wChunk 305 5 c} :=
  ⟨1, w_chunk _ _ _ [(20,43,63), (18,45,63), (17,46,63), (15,48,63), (12,51,63)] (by decide +kernel)⟩

def w_batch_310 : {c : ℕ // wChunk 310 5 c} :=
  ⟨1, w_chunk _ _ _ [(10,53,63), (9,54,63), (6,57,63), (5,58,63), (3,60,63)] (by decide +kernel)⟩

lemma w_span_0_10 : wChunk 0 10 4 :=
  w_join w_batch_0.property w_batch_5.property

lemma w_span_10_10 : wChunk 10 10 3 :=
  w_join w_batch_10.property w_batch_15.property

lemma w_span_20_10 : wChunk 20 10 0 :=
  w_join w_batch_20.property w_batch_25.property

lemma w_span_30_10 : wChunk 30 10 2 :=
  w_join w_batch_30.property w_batch_35.property

lemma w_span_40_10 : wChunk 40 10 2 :=
  w_join w_batch_40.property w_batch_45.property

lemma w_span_50_10 : wChunk 50 10 2 :=
  w_join w_batch_50.property w_batch_55.property

lemma w_span_60_10 : wChunk 60 10 1 :=
  w_join w_batch_60.property w_batch_65.property

lemma w_span_70_10 : wChunk 70 10 2 :=
  w_join w_batch_70.property w_batch_75.property

lemma w_span_80_10 : wChunk 80 10 3 :=
  w_join w_batch_80.property w_batch_85.property

lemma w_span_90_10 : wChunk 90 10 0 :=
  w_join w_batch_90.property w_batch_95.property

lemma w_span_100_10 : wChunk 100 10 0 :=
  w_join w_batch_100.property w_batch_105.property

lemma w_span_110_10 : wChunk 110 10 2 :=
  w_join w_batch_110.property w_batch_115.property

lemma w_span_120_10 : wChunk 120 10 2 :=
  w_join w_batch_120.property w_batch_125.property

lemma w_span_130_10 : wChunk 130 10 3 :=
  w_join w_batch_130.property w_batch_135.property

lemma w_span_140_10 : wChunk 140 10 2 :=
  w_join w_batch_140.property w_batch_145.property

lemma w_span_150_10 : wChunk 150 10 2 :=
  w_join w_batch_150.property w_batch_155.property

lemma w_span_160_10 : wChunk 160 10 2 :=
  w_join w_batch_160.property w_batch_165.property

lemma w_span_170_10 : wChunk 170 10 2 :=
  w_join w_batch_170.property w_batch_175.property

lemma w_span_180_10 : wChunk 180 10 2 :=
  w_join w_batch_180.property w_batch_185.property

lemma w_span_190_10 : wChunk 190 10 2 :=
  w_join w_batch_190.property w_batch_195.property

lemma w_span_200_10 : wChunk 200 10 2 :=
  w_join w_batch_200.property w_batch_205.property

lemma w_span_210_10 : wChunk 210 10 2 :=
  w_join w_batch_210.property w_batch_215.property

lemma w_span_220_10 : wChunk 220 10 3 :=
  w_join w_batch_220.property w_batch_225.property

lemma w_span_230_10 : wChunk 230 10 3 :=
  w_join w_batch_230.property w_batch_235.property

lemma w_span_240_10 : wChunk 240 10 2 :=
  w_join w_batch_240.property w_batch_245.property

lemma w_span_250_10 : wChunk 250 10 2 :=
  w_join w_batch_250.property w_batch_255.property

lemma w_span_260_10 : wChunk 260 10 2 :=
  w_join w_batch_260.property w_batch_265.property

lemma w_span_270_10 : wChunk 270 10 2 :=
  w_join w_batch_270.property w_batch_275.property

lemma w_span_280_10 : wChunk 280 10 2 :=
  w_join w_batch_280.property w_batch_285.property

lemma w_span_290_10 : wChunk 290 10 2 :=
  w_join w_batch_290.property w_batch_295.property

lemma w_span_300_10 : wChunk 300 10 2 :=
  w_join w_batch_300.property w_batch_305.property

lemma w_span_0_20 : wChunk 0 20 7 :=
  w_join w_span_0_10 w_span_10_10

lemma w_span_20_20 : wChunk 20 20 2 :=
  w_join w_span_20_10 w_span_30_10

lemma w_span_40_20 : wChunk 40 20 4 :=
  w_join w_span_40_10 w_span_50_10

lemma w_span_60_20 : wChunk 60 20 3 :=
  w_join w_span_60_10 w_span_70_10

lemma w_span_80_20 : wChunk 80 20 3 :=
  w_join w_span_80_10 w_span_90_10

lemma w_span_100_20 : wChunk 100 20 2 :=
  w_join w_span_100_10 w_span_110_10

lemma w_span_120_20 : wChunk 120 20 5 :=
  w_join w_span_120_10 w_span_130_10

lemma w_span_140_20 : wChunk 140 20 4 :=
  w_join w_span_140_10 w_span_150_10

lemma w_span_160_20 : wChunk 160 20 4 :=
  w_join w_span_160_10 w_span_170_10

lemma w_span_180_20 : wChunk 180 20 4 :=
  w_join w_span_180_10 w_span_190_10

lemma w_span_200_20 : wChunk 200 20 4 :=
  w_join w_span_200_10 w_span_210_10

lemma w_span_220_20 : wChunk 220 20 6 :=
  w_join w_span_220_10 w_span_230_10

lemma w_span_240_20 : wChunk 240 20 4 :=
  w_join w_span_240_10 w_span_250_10

lemma w_span_260_20 : wChunk 260 20 4 :=
  w_join w_span_260_10 w_span_270_10

lemma w_span_280_20 : wChunk 280 20 4 :=
  w_join w_span_280_10 w_span_290_10

lemma w_span_300_15 : wChunk 300 15 3 :=
  w_join w_span_300_10 w_batch_310.property

lemma w_span_0_40 : wChunk 0 40 9 :=
  w_join w_span_0_20 w_span_20_20

lemma w_span_40_40 : wChunk 40 40 7 :=
  w_join w_span_40_20 w_span_60_20

lemma w_span_80_40 : wChunk 80 40 5 :=
  w_join w_span_80_20 w_span_100_20

lemma w_span_120_40 : wChunk 120 40 9 :=
  w_join w_span_120_20 w_span_140_20

lemma w_span_160_40 : wChunk 160 40 8 :=
  w_join w_span_160_20 w_span_180_20

lemma w_span_200_40 : wChunk 200 40 10 :=
  w_join w_span_200_20 w_span_220_20

lemma w_span_240_40 : wChunk 240 40 8 :=
  w_join w_span_240_20 w_span_260_20

lemma w_span_280_35 : wChunk 280 35 7 :=
  w_join w_span_280_20 w_span_300_15

lemma w_span_0_80 : wChunk 0 80 16 :=
  w_join w_span_0_40 w_span_40_40

lemma w_span_80_80 : wChunk 80 80 14 :=
  w_join w_span_80_40 w_span_120_40

lemma w_span_160_80 : wChunk 160 80 18 :=
  w_join w_span_160_40 w_span_200_40

lemma w_span_240_75 : wChunk 240 75 15 :=
  w_join w_span_240_40 w_span_280_35

lemma w_span_0_160 : wChunk 0 160 30 :=
  w_join w_span_0_80 w_span_80_80

lemma w_span_160_155 : wChunk 160 155 33 :=
  w_join w_span_160_80 w_span_240_75

lemma w_span_0_315 : wChunk 0 315 63 :=
  w_join w_span_0_160 w_span_160_155

lemma w_read_inc {i j : ℕ} (h : i < j) (hj : j < 315) : wRead i < wRead j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have e : wRead j < wRead (j+1) :=
      (w_span_0_315.1 j (Nat.zero_le _) (by omega)).1 hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|he
    · exact e
    · exact lt_trans (ih he (by omega)) e

lemma w_row_exists (i : ℕ) :
    ∃ l : WLine, i < 315 → l ∈ wBase ∧ wMask l = wRead i ∧
      ∀ f, violationBit f l = wDot f (wRead i) := by
  by_cases h : i < 315
  · obtain ⟨a,b,c,he⟩ := (w_span_0_315.1 i (Nat.zero_le _) h).2
    have t := w_good he
    rw [← w_base_eq] at t
    exact ⟨_, fun _ => t⟩
  · exact ⟨∅,fun e => (h e).elim⟩

lemma w_enum : wBase.card = 315 ∧ ∀ f, (violatedContexts wBase f).card =
    ∑ i ∈ range 315, wCost f (wRead i) := by
  choose g hg using w_row_exists
  have hi : Set.InjOn g (↑(range 315) : Set ℕ) := by
    intro i hi j hj e
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have he := (hg i hi').2.1.symm.trans ((congrArg wMask e).trans (hg j hj').2.1)
    rcases lt_trichotomy i j with h|h|h
    · exact (ne_of_lt (w_read_inc h hj') he).elim
    · exact h
    · exact (ne_of_lt (w_read_inc h hi') he.symm).elim
  have hs : (range 315).image g ⊆ wBase := by
    intro l hl
    obtain ⟨i,h,rfl⟩ := mem_image.mp hl
    exact (hg i (mem_range.mp h)).1
  have hc : ((range 315).image g).card = 315 := (card_image_of_injOn hi).trans (card_range _)
  have he := eq_of_subset_of_card_le hs (w_upper.trans_eq hc.symm)
  refine ⟨he ▸ hc, ?_⟩
  intro f
  rw [w_sum_viol, ← he, sum_image hi]
  exact sum_congr rfl fun i h => congrArg ZMod.val ((hg i (mem_range.mp h)).2.2 f)

lemma w_attain : (violatedContexts wBase wRef).card = 63 := by
  rw [w_enum.2 wRef]
  have e := w_span_0_315.2
  simp only [wCost, w_dot_ref, zero_add] at e ⊢
  exact e

-- Slot i represents the line with index i modulo 315.
-- A bit set records the slots used so far in a family of parity arguments.
def wSlot (i : ℕ) := wRead (i % 315)

def wWeight (f : WVec → WBit) (x : ℕ) :=
  ∑ i ∈ range 1260, if x.testBit i then wCost f (wSlot i) else 0

lemma w_weight_add (f : WVec → WBit) {x y : ℕ} (h : x &&& y = 0) :
    wWeight f (x ||| y) = wWeight f x + wWeight f y := by
  unfold wWeight
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have e := congrArg (fun m : ℕ => m.testBit i) h
  change (x &&& y).testBit i = Nat.testBit 0 i at e
  rw [Nat.testBit_and,Nat.zero_testBit] at e
  rw [Nat.testBit_or]
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp [hx,hy] at e ⊢

lemma w_weight_single (f : WVec → WBit) {i : ℕ} (hi : i < 1260) :
    wWeight f (2 ^ i) = wCost f (wSlot i) := by
  simp [wWeight, Nat.testBit_two_pow, hi]

def wSlots : List ℕ → ℕ
  | [] => 0
  | i::t => 2^i ||| wSlots t

def wFresh : List ℕ → Bool
  | [] => true
  | i::t => decide (i < 1260 ∧ (2^i &&& wSlots t) = 0) && wFresh t

lemma w_weight_list (f : WVec → WBit) {t : List ℕ} (h : wFresh t = true) :
    wWeight f (wSlots t) = ((t.map wSlot).map (wCost f)).sum := by
  induction t with
  | nil => simp [wSlots,wWeight]
  | cons i t ih =>
    rw [wFresh,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [wSlots,w_weight_add f h.1.2,w_weight_single f h.1.1,ih h.2]
    rfl

def wCover (n x : ℕ) := ∀ f, n ≤ wWeight f x

lemma w_cover_join {a b x y : ℕ} (u : wCover a x) (v : wCover b y)
    {z : ℕ} (h : x &&& y = 0 ∧ x ||| y = z) : wCover (a+b) z := by
  intro f
  rw [← h.2,w_weight_add f h.1]
  exact Nat.add_le_add (u f) (v f)

def wGroupBits : List (List ℕ) → ℕ
  | [] => 0
  | t::ts => wSlots t ||| wGroupBits ts

def wGroupTest : List (List ℕ) → Bool
  | [] => true
  | t::ts => wBlockOK (t.map wSlot) && (wFresh t &&
      (decide (wSlots t &&& wGroupBits ts = 0) && wGroupTest ts))

lemma w_groups (l : List (List ℕ)) (h : wGroupTest l = true) :
    wCover (3 * l.length) (wGroupBits l) := by
  induction l with
  | nil => exact fun _ => Nat.zero_le _
  | cons t ts ih =>
    simp only [wGroupTest,Bool.and_eq_true,decide_eq_true_eq] at h
    have ht : wCover 3 (wSlots t) := by
      intro f
      rw [w_weight_list f h.2.1]
      exact w_block f h.1
    rw [List.length_cons,Nat.mul_succ,add_comm]
    exact w_cover_join ht (ih h.2.2.2) ⟨h.2.2.1,rfl⟩

lemma w_piece (n x : ℕ) (l : List (List ℕ)) (h : wGroupTest l = true ∧
    3 * l.length = n ∧ wGroupBits l = x) : wCover n x := by
  rw [← h.2.1, ← h.2.2]
  exact w_groups l h.1

-- Each mask carries a lower bound for the slots it selects.
def w_pack_0 : {x : ℕ // wCover 12 x} :=
  ⟨0x8000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000100200801000000000000000000000124800000000001290000200000000000000000000000000020f43d07a1e0f0f0787800000000002490000000000025200004,
   w_piece _ _
    [[2,76,82,21,26,194,173,131,167,148,188,186,150,165,133],
     [317,391,397,24,29,205,184,139,177,156,198,196,158,175,141],
     [632,79,85,336,341,520,499,140,178,157,199,197,159,176,142],
     [947,394,400,339,344,509,488,132,168,149,189,187,151,166,134]]
    (by decide +kernel)⟩

def w_pack_4 : {x : ℕ // wCover 12 x} :=
  ⟨0x200000000000000000000000000000000000000000000000000000000000000000000000000000060004000000000080040000000000000000000000000002040000840000000000000000210c0000c0f081e007801e10f08780780780000000000000000000408000108000000000000000042180001,
   w_piece _ _
    [[0,19,20,99,104,256,243,211,235,223,248,249,224,236,212],
     [315,334,335,123,130,314,299,263,291,277,306,307,278,292,264],
     [630,25,30,414,419,614,629,290,262,305,276,275,304,261,289],
     [945,340,345,438,445,558,571,238,214,251,226,225,250,213,237]]
    (by decide +kernel)⟩

def w_pack_8 : {x : ℕ // wCover 12 x} :=
  ⟨0x4000000000000000000000000000000000000000000000000000000000000000000000000000000810002000400100000000000000008040040200000000000000000000000000000000000000240d02f005e00f803e00f0078078078010080080400000000000000000000000000000000000000481a0,
   w_piece _ _
    [[5,7,18,283,313,204,183,215,217,240,242,282,280,310,308],
     [320,8,15,269,298,519,498,227,229,253,255,268,266,295,293],
     [635,322,333,584,613,174,195,267,265,296,294,228,230,252,254],
     [950,323,330,598,628,489,510,281,279,311,309,216,218,239,241]]
    (by decide +kernel)⟩

def w_pack_12 : {x : ℕ // wCover 12 x} :=
  ⟨0x400000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000020000100000800040001020410000000010204100000000000010000000000000000000000000004f03c2781e1f0f0f878204082000000002040820000000000002,
   w_piece _ _
    [[1,147,185,53,59,115,109,135,171,136,172,146,180,145,179],
     [316,462,500,66,73,122,129,144,182,143,181,137,169,138,170],
     [631,164,206,381,388,430,424,152,192,153,193,163,201,162,200],
     [946,479,521,368,374,437,444,161,203,160,202,154,190,155,191]]
    (by decide +kernel)⟩

def w_pack_16 : {x : ℕ // wCover 12 x} :=
  ⟨0x200000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000081082000000c3000000000000001250800000000000000000000000000000000000000000000001f3f7def7ff9860000000000000024a10,
   w_piece _ _
    [[4,78,84,9,17,128,110,87,107,100,126,125,103,106,90],
     [319,393,399,11,14,121,116,91,113,95,119,118,98,112,94],
     [634,77,83,324,332,431,436,96,120,92,114,111,93,117,97],
     [949,392,398,326,329,425,443,101,127,88,108,105,89,124,102]]
    (by decide +kernel)⟩

def w_pack_20 : {x : ℕ // wCover 12 x} :=
  ⟨0x800000000000000000000000000000000000000000000000000000000000000000000000000000100800100080020000000000000000000000000000000000000000000002184810820000000000020100f201f007c01e00f0078078078000000000000000000000000000004309021040000000000040,
   w_piece _ _
    [[6,75,86,297,312,72,65,207,210,219,222,285,288,300,303],
     [321,390,401,270,284,60,54,231,234,244,247,257,260,271,274],
     [636,80,81,585,599,380,387,232,233,245,246,258,259,272,273],
     [951,395,396,612,627,369,375,208,209,220,221,286,287,301,302]]
    (by decide +kernel)⟩

def w_pack_24 : {x : ℕ // wCover 12 x} :=
  ⟨0x10000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000204000084000c609a040000000000000000000000000000000000000000000000000000000000004f9e79fffff98c13408,
   w_piece _ _
    [[3,48,67,23,27,13,12,31,55,32,56,46,63,47,64],
     [318,43,74,338,342,16,10,35,49,36,50,41,70,42,71],
     [633,358,389,22,28,327,328,39,68,40,69,37,51,38,52],
     [948,363,382,337,343,325,331,44,61,45,62,33,57,34,58]]
    (by decide +kernel)⟩

def w_pack_28 : {x : ℕ // wCover 12 x} :=
  ⟨0x82000000000000009000000000000000000000000000000000000000000000000010200004200010400000000000001200000000356000035665480032a40000a10205081122089104000000000000000820814112000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_piece _ _
    [[645,706,753,364,377,608,581,446,578,463,606,601,469,573,452],
     [648,1021,760,352,362,545,569,501,566,480,541,534,487,559,508],
     [960,712,729,544,570,383,371,492,494,513,515,537,539,562,564],
     [963,1027,734,580,609,349,356,456,459,473,476,574,576,602,604]]
    (by decide +kernel)⟩

def w_pack_32 : {x : ℕ // wCover 12 x} :=
  ⟨0x8100002100041000000000000000003000000000000000000000000000000000000000000000000000000000008200000000000000000600654800032a40000000d58000d581109008848094404a20000000000000002082041044800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_piece _ _
    [[637,709,1049,366,379,597,625,512,620,491,591,586,495,615,516],
     [638,1024,1044,350,360,554,531,455,526,472,550,547,475,523,458],
     [952,715,1075,530,555,373,385,449,453,466,470,524,528,548,552],
     [953,1030,1068,596,626,354,347,483,486,504,507,589,593,618,622]]
    (by decide +kernel)⟩

def w_pack_36 : {x : ℕ // wCover 12 x} :=
  ⟨0x4080000000040400000000008200000812004001010000050810000000000488200000000000000810000000008089280010a0020090808002012040410a00000020414209200000404204104840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_piece _ _
    [[644,651,696,410,434,923,556,761,546,482,917,605,484,553,767],
     [647,966,703,407,429,860,595,538,468,592,823,816,587,465,852],
     [639,659,1018,402,422,624,885,471,874,828,617,619,830,565,477],
     [641,974,1011,416,442,532,895,527,774,579,497,490,888,771,525]]
    (by decide +kernel)⟩

def w_pack_40 : {x : ℕ // wCover 12 x} :=
  ⟨0x104000000a049400102000008020000000404000408000000442404a2000000000000000000000020800000140000000200888004082108900805102002404400000000022048101081412100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_piece _ _
    [[959,656,683,567,940,409,427,563,560,621,933,457,461,806,810],
     [962,971,689,846,583,432,412,787,790,514,517,529,839,577,572],
     [954,654,1004,870,611,418,440,551,862,607,603,781,785,502,506],
     [956,969,998,542,911,420,404,447,450,798,801,540,536,590,901]]
    (by decide +kernel)⟩

def w_pack_44 : {x : ℕ // wCover 12 x} :=
  ⟨0x40880800000000004010000000000000000000000000000000004010848400503002400020c0010881400000000000210020000200240000000040800900004d0000010000001000000000200000044082800000000010490200008008400001010002200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_piece _ _
    [[640,824,900,725,423,679,357,1076,861,448,549,505,892,822,893],
     [642,1139,914,722,441,667,384,1131,902,503,588,451,878,768,881],
     [643,835,942,411,737,361,686,511,616,1143,932,773,854,460,855],
     [646,1150,927,406,757,376,664,454,522,1086,840,831,919,518,922]]
    (by decide +kernel)⟩

def w_pack_48 : {x : ℕ // wCover 12 x} :=
  ⟨0x2000400200080000000000000000000020242004100000000000000000000000000000000026800024000400c000080081200080c000000420c00810000000008402000800010400008200000000000000001000000800200000080000000012022440900000002040200200000001080008400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_piece _ _
    [[958,814,1229,346,694,417,742,493,907,1121,906,791,875,478,561],
     [961,1129,1215,675,372,747,405,1102,865,474,868,496,575,809,887],
     [955,803,1242,351,700,426,733,464,842,1096,843,802,918,485,600],
     [957,1118,1257,669,367,719,433,1113,937,481,934,467,535,784,851]]
    (by decide +kernel)⟩

def w_pack_52 : {x : ℕ // wCover 12 x} :=
  ⟨0x800040000000000000008002000000000000000000000000420001200210800200010800000000018c031800000000000001261273000080018400c380000000000000004200000000001086000000800400000000000000008020000000000000000000000080002080080000040020820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_piece _ _
    [[649,710,794,359,984,841,853,403,543,1037,1161,838,783,850,782],
     [650,1025,777,1001,365,936,921,1057,1238,421,623,931,775,916,776],
     [655,705,815,1015,378,920,935,1040,1255,415,610,915,800,930,799],
     [660,1020,836,353,979,856,844,439,533,1062,1175,849,832,837,833]]
    (by decide +kernel)⟩

def w_pack_56 : {x : ℕ // wCover 12 x} :=
  ⟨0x400040100020000000080000400002000100001000011000484000200044040843000000000000013804e01b00d800000000030180003000000600000000000108000000000000000000000000000040040010020000000000000000000000000000008100021000004000400081000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_piece _ _
    [[965,716,1130,355,990,908,894,435,582,1072,1226,904,812,890,811],
     [964,1031,1151,994,370,866,879,1048,1200,413,557,864,820,877,821],
     [975,711,1109,1009,386,880,867,1052,1185,428,568,876,793,863,792],
     [970,1026,1092,348,982,891,905,408,594,1034,1210,889,765,903,766]]
    (by decide +kernel)⟩

def w_pack_60 : {x : ℕ // wCover 12 x} :=
  ⟨0x60030000000000000000c003012000000180012060000000000000000c0000000000000000001000200006006004c0380000000000c00000018000c06000c00018c00601902180672060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_piece _ _
    [[673,707,886,665,666,1089,1097,731,883,718,882,770,1156,779,1157],
     [697,708,929,692,691,1100,1090,755,909,736,910,778,1236,769,1237],
     [704,1023,944,681,682,1145,1115,717,897,730,898,827,1250,796,1249],
     [678,1022,873,677,676,1116,1148,735,872,754,871,795,1171,826,1170]]
    (by decide +kernel)⟩

def w_pack_64 : {x : ℕ // wCover 12 x} :=
  ⟨0x800100000c000c20610c000000000048060001200000600000000000030081000021000000000000c00600000000000000006018000000c01800030000018006180019806000c018001806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_piece _ _
    [[993,713,1244,661,662,1126,1138,750,926,744,925,808,1222,819,1223],
     [1019,714,1201,699,698,1135,1125,728,847,724,848,818,1193,807,1194],
     [1012,1029,1188,687,688,1108,1082,743,857,749,858,789,1183,764,1182],
     [988,1028,1259,672,671,1081,1105,723,939,727,938,763,1207,788,1206]]
    (by decide +kernel)⟩

def w_pack_68 : {x : ℕ // wCover 12 x} :=
  ⟨0x400002800a20002000050054000802408020480828088000000028420000400020082030000000a0010002000900100000000020002000002000040010008102081043000020000100500600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_piece _ _
    [[658,759,913,670,1014,805,1079,726,845,1043,1162,1127,1219,1083,1217],
     [973,752,899,997,668,1093,829,1045,1213,732,896,1099,1166,1147,1164],
     [657,745,928,981,680,1110,772,1033,1197,720,884,1117,1233,1091,1231],
     [972,739,943,701,987,786,1134,721,941,1038,1254,1107,1178,1137,1176]]
    (by decide +kernel)⟩

def w_pack_72 : {x : ℕ // wCover 12 x} :=
  ⟨0x400aa001200401401440010000a044100140404840121042a14480000000000440080010180000000001001000000000020080000000002000020001000041010240000000000202004008030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_piece _ _
    [[653,1067,1243,976,685,1103,817,1065,1241,748,924,1106,1190,1136,1192],
     [968,1074,1258,693,991,797,1085,756,869,1069,1186,1114,1245,1088,1247],
     [652,1054,1228,674,1006,780,1142,738,912,1051,1225,1098,1153,1146,1155],
     [967,1060,1214,1002,663,1122,762,1058,1172,741,859,1124,1202,1080,1204]]
    (by decide +kernel)⟩

def w_pack_76 : {x : ℕ // wCover 12 x} :=
  ⟨0x139400000001b28d8a0000009c501200009000120009000000000c699000120001806900000000000000000000000000000000000040200201000000000004084100000000040841000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_piece _ _
    [[690,746,834,985,986,1246,1154,1041,1160,1042,1253,1251,1144,1158,1141],
     [695,740,813,980,983,1203,1191,1046,1198,1047,1211,1208,1123,1195,1120],
     [684,758,804,996,995,1189,1205,1032,1212,1035,1199,1196,1104,1209,1101],
     [702,751,825,1016,1013,1152,1248,1036,1256,1039,1163,1159,1087,1252,1084]]
    (by decide +kernel)⟩

def w_pack_80 : {x : ℕ // wCover 12 x} :=
  ⟨0x18d4935000000093a63a00020103100818000c00062c5a9a40000000205a98120060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_piece _ _
    [[1005,1066,1119,1003,1000,1232,1165,1064,1173,1063,1239,1234,1111,1168,1112],
     [1010,1073,1140,1008,1007,1218,1177,1071,1184,1070,1224,1220,1132,1180,1133],
     [999,1055,1149,989,992,1179,1216,1053,1227,1050,1187,1181,1077,1221,1078],
     [1017,1061,1128,977,978,1167,1230,1059,1240,1056,1174,1169,1094,1235,1095]]
    (by decide +kernel)⟩

def w_union_0_24 : {x : ℕ // wCover 24 x} :=
  ⟨0xa00000000000000000000000000000000000000000000000000000000000000000000000000000160004000000000080040000000010020080100000000002040000840012480000000000339c0002c0f081e007801e10f087807807820f43d07a1e0f0f0787c08000108002490000000000067380005,
   w_cover_join w_pack_0.property w_pack_4.property (by decide +kernel)⟩

def w_union_8_24 : {x : ℕ // wCover 24 x} :=
  ⟨0x4400000000000000000000000000000000000000000000000000000000000000000000000000000890002000400100000000000000028040140200800040001020410000000010204100000000240d12f005e00f803e00f007807807805f0bc2f85e1f0f0f8782040820000000020408200000000481a2,
   w_cover_join w_pack_8.property w_pack_12.property (by decide +kernel)⟩

def w_union_16_24 : {x : ℕ // wCover 24 x} :=
  ⟨0xa00000000000000000000000000000000000000000000000000000000000000000000000000000140800100080020000000000000000000000000000000000081082000002db4810820000000012528100f201f007c01e00f00780780780000000000000000001f3f7def7ffdb69021040000000024a50,
   w_cover_join w_pack_16.property w_pack_20.property (by decide +kernel)⟩

def w_union_24_24 : {x : ℕ // wCover 24 x} :=
  ⟨0x82000000000000009001000000000000000000000000000000000000000000000010200004200010400000000000001200200000356000035665480032a40000a10205081122089104000000000000020c2081c5120c609a040000000000000000000000000000000000000000000000000000000000004f9e79fffff98c13408,
   w_cover_join w_pack_24.property w_pack_28.property (by decide +kernel)⟩

def w_union_32_24 : {x : ℕ // wCover 24 x} :=
  ⟨0x8100002100041040800000000404003000000082000008120040010100000508100000000004882000000000008208100000000080892e0075e80203bac0800201f5c041df81109028c5c29d604a20404204104840002082041044800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_cover_join w_pack_32.property w_pack_36.property (by decide +kernel)⟩

def w_union_40_24 : {x : ℕ // wCover 24 x} :=
  ⟨0x408808000000000040100000000000000000104000000a0494005030848480703002404060c0418881400442404a20210020000200240000000248800901404d0000210888005082108900a05102046486c000000000324d830108941a500001010002200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_cover_join w_pack_40.property w_pack_44.property (by decide +kernel)⟩

def w_union_48_24 : {x : ℕ // wCover 24 x} :=
  ⟨0x280044020008000000000800200000002024200410000000042000120021080020001080002680003cc03580c0000800812012e1e730000c20d8481c3800000084020008042104000082010860000008004010000008002000080a00000000120224409000000820422802800000410a0828400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_cover_join w_pack_48.property w_pack_52.property (by decide +kernel)⟩

def w_union_56_24 : {x : ℕ // wCover 24 x} :=
  ⟨0x60030040004010002000c003092000400182012160001000011000484c00200044040843000010002000073864e4db38d800000000c3018001b000c06600c00018c00709902180672060000000000000000040040010020000000000000000000000000000008100021000004000400081000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_cover_join w_pack_56.property w_pack_60.property (by decide +kernel)⟩

def w_union_64_24 : {x : ℕ // wCover 24 x} :=
  ⟨0x840100280ca20c22610c50054000806c0e0205a08280e8000000028423008500022182030000000ac0160020009001000000601a000200c01a0003400101881638811db06002c018101d06600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_cover_join w_pack_64.property w_pack_68.property (by decide +kernel)⟩

def w_union_72_24 : {x : ℕ // wCover 24 x} :=
  ⟨0x539ea0012005b3cd9e4001009cf0561001d0405a401b1042a1448c699000120441886910180000000001001000000000020080000040202201020001000045094340000000040a43004008030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_cover_join w_pack_72.property w_pack_76.property (by decide +kernel)⟩

def w_union_0_48 : {x : ℕ // wCover 48 x} :=
  ⟨0x4e000000000000000000000000000000000000000000000000000000000000000000000000000009f00060004001000800400000000380601c0300800040003060410840012490204100000339e40d3eff0dfe0ff83fe1ff0ff87f87f87ffffffffffffffffffe0c0821080024920408200000673c81a7,
   w_cover_join w_union_0_24.property w_union_8_24.property (by decide +kernel)⟩

def w_union_16_48 : {x : ℕ // wCover 48 x} :=
  ⟨0x8200000000000000900b000000000000000000000000000000000000000000000010200004200010400000000000001201608001356800235665480032a40000a1020508112208910481082000002db68d28a1c5120c61bf2c100f201f007c01e00f00780780780000000000000000001f3f7def7ffdb6dfbf7dfffff98c37e58,
   w_cover_join w_union_16_24.property w_union_24_24.property (by decide +kernel)⟩

def w_union_32_48 : {x : ℕ // wCover 48 x} :=
  ⟨0x408808000000000040181000021000410408104000004a44970050308ca48070b122444070d04188d1c10442404a2069822000020024082081024880090948dfe0077f88a83bfc8a10a91ffc551ffc758fc28c5c29d636ef870528d51ed40003092043244800000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_cover_join w_union_32_24.property w_union_40_24.property (by decide +kernel)⟩

def w_union_48_48 : {x : ℕ // wCover 48 x} :=
  ⟨0x2860470240084010002008c0230920006025a2053160001004211012486d082020441488432680103ce03587f864ecdbb9f812e1e730c30da0d9f81cf86600c0841ac00f0db1258067a2610860000008004010400408102200080a000000001202244090000008a1422a12800040414a08a9400000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_cover_join w_union_48_24.property w_union_56_24.property (by decide +kernel)⟩

def w_union_64_48 : {x : ℕ // wCover 48 x} :=
  ⟨0xd79fa0292ca7bfefff4c5105dcf0d67c0fd245fac29bf842a1448eedb300970443a9eb131800000ac0170030009001000200e01a004220e21b0203410101cd1f7bc11db06006ca5b105d0e630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_cover_join w_union_64_24.property w_union_72_24.property (by decide +kernel)⟩

def w_union_0_96 : {x : ℕ // wCover 96 x} :=
  ⟨0x8200000000000000900fe00000000000000000000000000000000000000000000010200004200010400000000000001201ff8007356c003356e54c0032a40038a703c53819220c9107870c3084003fff8f2cb1c5123ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
   w_cover_join w_union_0_48.property w_union_16_48.property (by decide +kernel)⟩

def w_union_32_96 : {x : ℕ // wCover 96 x} :=
  ⟨0x2860470240084010002008c0230d2880e025a20531640191042131124c7d48a12444148ce76ff0153fe8ffcfff6ffefffdff1fe5ffbddf1de4fdfcbefefe22c0843ac24f8fb935a4efa2f19cedfe007ff8ca93ffcca91ab3ffcd5bffc758fc3ac7e6ddf36ef878f3cf7bffc00070d34e3aedc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_cover_join w_union_32_48.property w_union_48_48.property (by decide +kernel)⟩

def w_union_64_60 : {x : ℕ // wCover 60 x} :=
  ⟨0xd79fb8fdbff7bfefffdff73fdcf2d77f1fda5dface9bfe6efbdeceedb300b75edbbbeb731800000ac0170030009001000200e01a004220e21b0203410101cd1f7bc11db06006ca5b105d0e630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   w_cover_join w_union_64_48.property w_pack_80.property (by decide +kernel)⟩

def w_union_0_192 : {x : ℕ // wCover 192 x} :=
  ⟨0x2860470240084010002008c0230d2880e025a20531640191042131124cff48a12444148ce7fffff53fe8ffcfff6ffefffdff1fe5ffbddf1de4fdfcbefefe32e0843ee24f9ff935a4efa2f19cfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
   w_cover_join w_union_0_96.property w_union_32_96.property (by decide +kernel)⟩

def w_union_0_252 : {x : ℕ // wCover 252 x} :=
  ⟨0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
   w_cover_join w_union_0_192.property w_union_64_60.property (by decide +kernel)⟩

lemma w_four_general (k : ℕ) (g : ℕ → ℕ) :
    (∑ i ∈ range (k + (k + (k + k))), g (i % k)) = 4 * ∑ i ∈ range k, g i := by
  have first : (∑ i ∈ range k, g (i % k)) = ∑ i ∈ range k, g i :=
    sum_congr rfl fun i h => congrArg g (Nat.mod_eq_of_lt (mem_range.mp h))
  have step (n : ℕ) :
      (∑ i ∈ range (k+n), g (i % k)) =
      (∑ i ∈ range k, g i) + ∑ i ∈ range n, g (i % k) := by
    rw [sum_range_add,first]
    simp only [Nat.add_mod_left]
  rw [step,step (k + k),step k,first]
  omega

lemma w_four (g : ℕ → ℕ) :
    (∑ i ∈ range 1260, g (i % 315)) = 4 * ∑ i ∈ range 315, g i :=
  w_four_general 315 g

lemma w_weight_le (f : WVec → WBit) (x : ℕ) :
    wWeight f x ≤ 4 * (violatedContexts wBase f).card := by
  rw [w_enum.2,← w_four (fun i => wCost f (wRead i))]
  apply sum_le_sum
  intro i _
  unfold wSlot
  split
  · exact le_rfl
  · exact Nat.zero_le _

lemma w_lower (f : WVec → WBit) :
    63 ≤ (violatedContexts wBase f).card := by
  have h : 252 ≤ 4 * (violatedContexts wBase f).card :=
    (w_union_0_252.property f).trans (w_weight_le f _)
  omega

lemma w_min {n : ℕ} (D : Finset (Finset (PauliLabel n))) (k : ℕ)
    (h : ∀ f, k ≤ (violatedContexts D f).card) (g : PauliLabel n → WBit)
    (hg : (violatedContexts D g).card = k) : contextualityDegree D = k := by
  unfold contextualityDegree
  apply le_antisymm
  · exact Nat.sInf_le ⟨g,hg⟩
  · obtain ⟨f,hf⟩ := Nat.sInf_mem (Set.range_nonempty (fun f => (violatedContexts D f).card))
    exact hf ▸ h f

abbrev WULine := Finset WUp
@[irreducible] def wB := reducedPerp poleZIII
lemma w_B_eq : wB = reducedPerp poleZIII := by unfold wB; rfl

def wLift (a : WVec) (s : WBit) : WUp := ![(0,s), a 0,a 1,a 2]
def wPr (L : WULine) := L.image projectLift
def wTrip {n : ℕ} (a b : PauliLabel n) : Finset (PauliLabel n) := {a,b,a+b}
def wUpLine (a b : WVec) (u : WBit × WBit) :=
  wTrip (wLift a u.1) (wLift b u.2)

lemma w_proj (a : WVec) (s : WBit) : projectLift (wLift a s) = a := by
  funext i
  fin_cases i <;> rfl

lemma w_pradd (a b : WUp) : projectLift (a+b) = projectLift a + projectLift b := by
  funext i
  fin_cases i <;> rfl

lemma w_ladd (a b : WVec) (s t : WBit) :
    wLift a s + wLift b t = wLift (a+b) (s+t) := by
  funext i
  fin_cases i <;> rfl

lemma w_perp (x : WUp) : symplecticPair poleZIII x = (x 0).1 := by
  unfold symplecticPair
  rw [Fin.sum_univ_succ]
  have hz (i : Fin 3) : poleZIII i.succ = 0 := by fin_cases i <;> rfl
  simp only [hz,Prod.fst_zero,Prod.snd_zero,zero_mul,sum_const_zero,add_zero]
  change 0 * (x 0).2 + 1 * (x 0).1 = _
  rw [zero_mul,zero_add,one_mul]

lemma w_tail (a : WVec) (s : WBit) (i : Fin 3) : wLift a s i.succ = a i := by
  fin_cases i <;> rfl

lemma w_repr (x : WUp) (h : symplecticPair poleZIII x = 0) :
    x = wLift (projectLift x) (x 0).2 := by
  rw [w_perp] at h
  funext i
  fin_cases i
  · exact Prod.ext h rfl
  all_goals rfl

lemma w_pair (a b : WVec) (s t : WBit) :
    symplecticPair (wLift a s) (wLift b t) = symplecticPair a b := by
  unfold symplecticPair
  rw [Fin.sum_univ_succ]
  simp only [w_tail]
  exact (congrArg (· + symplecticPair a b)
    (show (0 : WBit) * t + s * 0 = 0 by rw [zero_mul,mul_zero,zero_add])).trans (zero_add _)

lemma w_cross (a b : WVec) (s t : WBit) :
    wC (wLift a s) (wLift b t) = wC a b := by
  unfold wC
  rw [Fin.sum_univ_succ]
  simp only [w_tail]
  exact (congrArg (· + wC a b) (mul_zero (s.val : ZMod 4))).trans (zero_add _)

lemma w_raw_up (a b c : WVec) (s t u : WBit) :
    wRaw (wLift a s) (wLift b t) (wLift c u) = wRaw a b c := by
  simp only [wRaw,w_cross]

lemma w_pr_up (a b : WVec) (u : WBit × WBit) :
    wPr (wUpLine a b u) = wTrip a b := by
  simp [wPr,wUpLine,wTrip,w_pradd,w_proj]

lemma w_lnz {a : WVec} (ha : a ≠ 0) (s : WBit) : wLift a s ≠ 0 :=
  fun e => ha ((w_proj a s).symm.trans ((congrArg projectLift e).trans (by funext i; fin_cases i <;> rfl)))

lemma w_lne {a b : WVec} (hn : a ≠ b) (s t : WBit) : wLift a s ≠ wLift b t :=
  fun e => hn ((w_proj a s).symm.trans ((congrArg projectLift e).trans (w_proj b t)))

lemma w_red {n : ℕ} {p : PauliLabel n} {l : Finset (PauliLabel n)} :
    l ∈ reducedPerp p ↔ l ∈ isotropicLines n ∧
      (∀ x ∈ l, symplecticPair p x = 0) ∧ p ∉ l := by
  rw [reducedPerp,mem_sdiff,polePencil,mem_filter,perpLines,mem_filter]
  constructor
  · rintro ⟨⟨hl,hs⟩,h⟩
    exact ⟨hl,fun _ hx => (mem_filter.mp (hs hx)).2,fun hp => h ⟨⟨hl,hs⟩,hp⟩⟩
  · rintro ⟨hl,hs,h⟩
    exact ⟨⟨hl,fun x hx => mem_filter.mpr ⟨mem_erase.mpr
      ⟨w_line_pt hl hx,mem_univ _⟩,hs x hx⟩⟩,fun e => h e.2⟩

def wValid (a b : WVec) :=
  a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ symplecticPair a b = 0

lemma w_base_mem {l : WLine} : l ∈ wBase ↔ ∃ a b, wValid a b ∧ l = wTrip a b := by
  rw [w_base_eq,w_mem]
  simp only [wValid,wTrip,and_assoc]

lemma w_base_thru {l : WLine} {a : WVec} (h : l ∈ wBase) (ha : a ∈ l) :
    ∃ b, wValid a b ∧ l = wTrip a b := by
  have e := @w_thru 3 l
  rw [← w_base_eq] at e
  obtain ⟨b,hb,hn,hs,he⟩ := e h ha
  exact ⟨b,⟨w_base_pt h ha,hb,hn,hs⟩,he⟩

lemma w_up_spec {L : WULine} :
    L ∈ wB ↔ (∃ x y : WUp, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ symplecticPair x y = 0 ∧
      L = wTrip x y) ∧ (∀ x ∈ L, symplecticPair poleZIII x = 0) ∧ poleZIII ∉ L := by
  rw [w_B_eq,w_red,w_mem]
  rfl

lemma w_up_basic {L : WULine} (h : L ∈ wB) :
    L.card = 3 ∧ (∀ x ∈ L, projectLift x ≠ 0 ∧ x = wLift (projectLift x) (x 0).2) ∧
    (∀ x ∈ L, ∀ y ∈ L, x ≠ y → L = wTrip x y) := by
  obtain ⟨⟨a,b,ha,hb,hn,hs,he⟩,hp,ho⟩ := w_up_spec.mp h
  have t {n : ℕ} {x y : PauliLabel n} (hx : x ≠ 0) (hy : y ≠ 0)
      (hne : x ≠ y) (hs : symplecticPair x y = 0) :
      (wTrip x y).card = 3 ∧ (∀ z ∈ wTrip x y, z ≠ 0) ∧
      (∀ u ∈ wTrip x y, ∀ v ∈ wTrip x y, u ≠ v → wTrip x y = wTrip u v) := by
    have hl : wTrip x y ∈ isotropicLines n := w_mem.mpr ⟨_,_,hx,hy,hne,hs,rfl⟩
    exact ⟨w_line_card hl,fun _ => w_line_pt hl,fun _ hu _ hv => w_two hl hu hv⟩
  have hh := t ha hb hn hs
  rw [← he] at hh
  refine ⟨hh.1,?_,hh.2.2⟩
  intro x hx
  have e := w_repr x (hp x hx)
  refine ⟨?_,e⟩
  intro hz
  rw [hz] at e
  rcases w_cases (x 0).2 with h0|h1
  · rw [h0] at e
    exact hh.2.1 x hx (e.trans (by funext i; fin_cases i <;> rfl))
  · rw [h1] at e
    have he' : x = poleZIII := e.trans rfl
    exact ho (he' ▸ hx)

lemma w_up_proj {L : WULine} (h : L ∈ wB) : wPr L ∈ wBase := by
  obtain ⟨a,b,ha,hb,hn,hs,he⟩ := (w_up_spec.mp h).1
  have t := (w_up_basic h).2.1
  have h₁ := t a (by rw [he]; simp [wTrip])
  have h₂ := t b (by rw [he]; simp [wTrip])
  have h₃ := t (a+b) (by rw [he]; simp [wTrip])
  have hv : projectLift a ≠ projectLift b := by
    intro eq
    apply h₃.1
    rw [w_pradd,eq,w_twiceV]
  have hp : symplecticPair (projectLift a) (projectLift b) = 0 := by
    calc
      _ = symplecticPair (wLift (projectLift a) (a 0).2)
          (wLift (projectLift b) (b 0).2) := (w_pair _ _ _ _).symm
      _ = 0 := by rw [← h₁.2,← h₂.2,hs]
  rw [w_base_mem]
  exact ⟨_,_,⟨h₁.1,h₂.1,hv,hp⟩,by rw [he]; simp [wPr,wTrip,w_pradd]⟩

lemma w_up_in {a b : WVec} (h : wValid a b) (u : WBit × WBit) : wUpLine a b u ∈ wB := by
  obtain ⟨ha,hb,hn,hs⟩ := h
  rw [w_up_spec]
  refine ⟨⟨_,_,w_lnz ha u.1,w_lnz hb u.2,w_lne hn _ _,(w_pair _ _ _ _).trans hs,
    rfl⟩,?_,?_⟩
  · intro x hx
    simp only [wUpLine,wTrip,w_ladd,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> rw [w_perp] <;> rfl
  · intro he
    have hp : projectLift poleZIII ∈ wPr (wUpLine a b u) := mem_image_of_mem _ he
    rw [w_pr_up] at hp
    exact w_base_pt (w_base_mem.mpr ⟨_,_,⟨ha,hb,hn,hs⟩,rfl⟩) hp
      (by funext i; fin_cases i <;> rfl)

lemma w_up_cover {a b : WVec} (hv : wValid a b) {L : WULine} (h : L ∈ wB)
    (he : wPr L = wTrip a b) : ∃ u, wUpLine a b u = L := by
  have ha : a ∈ wPr L := by rw [he]; simp [wTrip]
  have hb : b ∈ wPr L := by rw [he]; simp [wTrip]
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have t := (w_up_basic h).2
  have hn : x ≠ y := fun e => hv.2.2.1 (congrArg projectLift e)
  exact ⟨((x 0).2,(y 0).2),by
    unfold wUpLine
    dsimp only
    rw [← (t.1 x hx).2,← (t.1 y hy).2,← t.2 x hx y hy hn]⟩

lemma w_up_left {a b : WVec} (h : wValid a b) (u : WBit × WBit) (s : WBit) :
    wLift a s ∈ wUpLine a b u ↔ u.1 = s := by
  simp only [wUpLine,wTrip,w_ladd,mem_insert,mem_singleton]
  rw [or_iff_left (not_or.mpr ⟨w_lne h.2.2.1 _ _,w_lne (w_ab h.2.1) _ _⟩)]
  exact ⟨fun e => (congrArg (fun v : WUp => (v 0).2) e).symm,fun e => by rw [e]⟩

lemma w_up_inj {a b : WVec} (h : wValid a b) : Function.Injective (wUpLine a b) := by
  intro u v e
  apply Prod.ext
  · apply (w_up_left h u v.1).mp
    rw [e]
    exact (w_up_left h v _).mpr rfl
  · have hb : wLift b v.2 ∈ wUpLine a b u := by rw [e]; simp [wUpLine,wTrip]
    simp only [wUpLine,wTrip,w_ladd,mem_insert,mem_singleton] at hb
    rcases hb with he|he|he
    · exact (w_lne h.2.2.1.symm _ _ he).elim
    · exact (congrArg (fun z : WUp => (z 0).2) he).symm
    · exact (w_lne (w_ba h.1) _ _ he).elim

lemma w_fiber_eq {a b : WVec} (h : wValid a b) :
    (wB.filter fun L => wPr L = wTrip a b) = univ.image (wUpLine a b) := by
  ext L
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨hl,he⟩
    obtain ⟨u,rfl⟩ := w_up_cover h hl he
    exact ⟨u,mem_univ _,rfl⟩
  · rintro ⟨u,_,rfl⟩
    exact ⟨w_up_in h u,w_pr_up _ _ _⟩

lemma w_fiber {l : WLine} (hl : l ∈ wBase) :
    (wB.filter fun L => wPr L = l).card = 4 := by
  obtain ⟨a,b,h,rfl⟩ := w_base_mem.mp hl
  rw [w_fiber_eq h,card_image_of_injective _ (w_up_inj h),card_univ]
  simp [WBit]

def wOver (H : Finset WLine) := wB.filter fun L => wPr L ∈ H

lemma w_over_card {H : Finset WLine} (hh : H ⊆ wBase) :
    (wOver H).card = H.card * 4 := by
  unfold wOver
  rw [← sum_card_fiberwise_eq_card_filter]
  rw [sum_congr rfl (fun l (hl : l ∈ H) => w_fiber (hh hl)),sum_const,smul_eq_mul]

lemma w_B_card : wB.card = 1260 := by
  have e : wOver wBase = wB := filter_true_of_mem (fun _ h => w_up_proj h)
  rw [← e,w_over_card (Subset.refl _),w_enum.1]

lemma w_up_bit (f : WUp → WBit) {a b : WVec} (h : wValid a b) (u : WBit × WBit) :
    violationBit f (wUpLine a b u) = wRaw a b (a+b) +
      f (wLift a u.1) + f (wLift b u.2) + f (wLift (a+b) (u.1+u.2)) := by
  obtain ⟨ha,hb,hn,hs⟩ := h
  unfold wUpLine wTrip
  rw [w_tri f (w_lnz ha _) (w_lnz hb _) (w_lne hn _ _) ((w_pair _ _ _ _).trans hs),
    w_ladd,w_raw_up]

lemma w_repeated (f : WVec → WBit) {L : WULine} (h : L ∈ wB) :
    violationBit (f ∘ projectLift) L = violationBit f (wPr L) := by
  obtain ⟨a,b,hv,he⟩ := w_base_mem.mp (w_up_proj h)
  obtain ⟨u,rfl⟩ := w_up_cover hv h he
  rw [w_up_bit _ hv,he]
  obtain ⟨ha,hb,hn,hs⟩ := hv
  unfold wTrip
  rw [w_tri f ha hb hn hs]
  simp only [Function.comp_apply,w_proj]

lemma w_support (f : WVec → WBit) :
    violatedContexts wB (f ∘ projectLift) = wOver (violatedContexts wBase f) := by
  ext L
  simp only [violatedContexts,wOver,mem_filter]
  exact ⟨fun h => ⟨h.1,w_up_proj h.1,(w_repeated f h.1).symm.trans h.2⟩,
    fun h => ⟨h.1,(w_repeated f h.1).trans h.2.2⟩⟩

-- Nondegeneracy parametrizes the 64 linear functionals by vectors z.
def wEval (a b z : WVec) : WBit × WBit := (symplecticPair a z,symplecticPair b z)

lemma w_eval_add (a b z t : WVec) :
    wEval a b (z+t) = wEval a b z + wEval a b t := by
  exact Prod.ext (w_add _ _ _) (w_add _ _ _)

lemma w_hit {a : WVec} (ha : a ≠ 0) : ∃ z, symplecticPair a z = 1 := by
  by_contra! h
  exact ha (w_separates _ fun z => (w_cases _).resolve_right (h z))

lemma w_first {a b : WVec} (ha : a ≠ 0) (hn : a ≠ b) :
    ∃ z, wEval a b z = (1,0) := by
  obtain ⟨x,hx⟩ := w_hit ha
  obtain ⟨z,hz⟩ := w_hit (w_nz hn)
  rw [w_left] at hz
  rcases w_cases (symplecticPair b x) with h|h
  · exact ⟨x,Prod.ext hx h⟩
  rcases w_cases (symplecticPair a z) with e|e
  · rw [e,zero_add] at hz
    exact ⟨x+z,by simp [wEval,w_add,hx,e,h,hz,w_twice]⟩
  · have he : symplecticPair b z = 0 :=
      add_left_cancel ((e ▸ hz : 1 + symplecticPair b z = 1).trans (add_zero _).symm)
    exact ⟨z,Prod.ext e he⟩

lemma w_eval_surj {a b : WVec} (h : wValid a b) : Function.Surjective (wEval a b) := by
  obtain ⟨ha,hb,hn,_⟩ := h
  obtain ⟨x,hx⟩ := w_first ha hn
  obtain ⟨y,hy⟩ := w_first hb hn.symm
  have ht : wEval a b y = (0,1) := congrArg Prod.swap hy
  rintro ⟨s,t⟩
  rcases w_cases s with rfl|rfl <;> rcases w_cases t with rfl|rfl
  · exact ⟨0,by simp [wEval,symplecticPair]⟩
  · exact ⟨y,ht⟩
  · exact ⟨x,hx⟩
  · exact ⟨x+y,by rw [w_eval_add,hx,ht]; rfl⟩

lemma w_uniform {a b : WVec} (h : wValid a b) (u : WBit × WBit) :
    (univ.filter fun z => wEval a b z = u).card = 16 := by
  have he (v : WBit × WBit) :
      (univ.filter fun z => wEval a b z = v).card =
      (univ.filter fun z => wEval a b z = u).card := by
    obtain ⟨t,ht⟩ := w_eval_surj h (u-v)
    apply card_bij (fun z _ => z+t)
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _,by rw [w_eval_add,(mem_filter.mp hz).2,ht]; abel⟩
    · intro x _ y _ e
      exact add_right_cancel e
    · intro z hz
      refine ⟨z+t,mem_filter.mpr ⟨mem_univ _,?_⟩,by rw [add_assoc,w_twiceV,add_zero]⟩
      have hh : wEval a b t + wEval a b t = 0 := Prod.ext (w_twice _) (w_twice _)
      have ht' : u = v + wEval a b t := by rw [ht]; abel
      rw [w_eval_add,(mem_filter.mp hz).2,ht',add_assoc,hh,add_zero]
  have hh := sum_card_fiberwise_eq_card_filter univ univ (wEval a b)
  rw [sum_congr rfl (fun v _ => he v),sum_const,smul_eq_mul] at hh
  have hc : Fintype.card (WBit × WBit) = 4 := by simp [WBit]
  rw [card_univ,hc,filter_true_of_mem (fun _ _ => mem_univ _),card_univ,w_card_V] at hh
  omega

def wRestrict (f : WUp → WBit) (z x : WVec) := f (wLift x (symplecticPair x z))

lemma w_section_bit (f : WUp → WBit) {a b : WVec} (h : wValid a b) (z : WVec) :
    violationBit (wRestrict f z) (wTrip a b) =
    violationBit f (wUpLine a b (wEval a b z)) := by
  rw [w_up_bit f h]
  obtain ⟨ha,hb,hn,hs⟩ := h
  unfold wTrip
  rw [w_tri _ ha hb hn hs]
  simp only [wRestrict,wEval,w_left]

-- Group the 64 restrictions by their two values on a generating pair.
lemma w_section_sum (f : WUp → WBit) {l : WLine} (hl : l ∈ wBase) :
    (∑ z, (violationBit (wRestrict f z) l).val) =
    16 * ∑ L ∈ wB with wPr L = l, (violationBit f L).val := by
  obtain ⟨a,b,h,rfl⟩ := w_base_mem.mp hl
  rw [w_fiber_eq h,sum_image (w_up_inj h).injOn,mul_sum]
  rw [← sum_fiberwise_of_maps_to (g := wEval a b) (t := univ) (fun _ _ => mem_univ _)
    (fun z => (violationBit (wRestrict f z) (wTrip a b)).val)]
  apply sum_congr rfl
  intro u _
  have e (z : WVec) (hz : z ∈ univ.filter fun z => wEval a b z = u) :
      (violationBit (wRestrict f z) (wTrip a b)).val =
      (violationBit f (wUpLine a b u)).val := by
    rw [w_section_bit f h, (mem_filter.mp hz).2]
  rw [sum_congr rfl e,sum_const,smul_eq_mul,w_uniform h]

lemma w_up_lower (f : WUp → WBit) : 252 ≤ (violatedContexts wB f).card := by
  have hh : (∑ _ : WVec, 63) ≤ ∑ z, (violatedContexts wBase (wRestrict f z)).card :=
    sum_le_sum fun z _ => w_lower _
  simp only [w_sum_viol] at hh
  rw [sum_const,smul_eq_mul,card_univ,w_card_V,sum_comm,
    sum_congr rfl (fun l hl => w_section_sum f hl),← mul_sum,
    sum_fiberwise_of_maps_to (fun _ h => w_up_proj h)] at hh
  rw [w_sum_viol]
  exact (show ∀ m : ℕ, 64 * 63 ≤ 16 * m → 252 ≤ m by intro m; omega) _ hh

lemma w_B_attained (f : WVec → WBit) (hf : (violatedContexts wBase f).card = 63) :
    (violatedContexts wB (f ∘ projectLift)).card = 252 :=
  (congrArg Finset.card (w_support f)).trans
    ((w_over_card (H := violatedContexts wBase f) (filter_subset _ _)).trans
      (congrArg (fun n : ℕ => n * 4) hf))

lemma w_B_min : contextualityDegree wB = 252 :=
  w_min wB 252 w_up_lower (wRef ∘ projectLift) (w_B_attained wRef w_attain)

lemma w_regular {H : Finset WLine} (h : classicalHexagon H) (hmin : 63 ≤ H.card) :
    H.card = 63 ∧ ∀ p ∈ pauliPoints 3, (wStar H p).card = 3 := by
  have hs (p : WVec) (_ : p ∈ pauliPoints 3) := w_planar h p
  have hu := sum_le_sum hs
  have e := w_inc H (w_base_h h)
  rw [e,sum_const,smul_eq_mul,w_points] at hu
  refine ⟨by omega, (sum_eq_sum_iff_of_le hs).mp ?_⟩
  rw [e,sum_const,smul_eq_mul,w_points]
  omega

def wDeg (D : Finset WULine) (x : WUp) := (D.filter fun L => x ∈ L).card

lemma w_two_lifts {a b : WVec} (h : wValid a b) (s : WBit) :
    ((wB.filter fun L => wPr L = wTrip a b).filter fun L => wLift a s ∈ L).card = 2 := by
  rw [w_fiber_eq h]
  have e : ((univ.image (wUpLine a b)).filter fun L => wLift a s ∈ L) =
      univ.image (fun t : WBit => wUpLine a b (s,t)) := by
    ext L
    rw [mem_filter,mem_image,mem_image]
    constructor
    · rintro ⟨⟨⟨u,v⟩,_,rfl⟩,hl⟩
      have hu : u = s := (w_up_left h (u,v) s).mp hl
      exact ⟨v,mem_univ _,by rw [hu]⟩
    · rintro ⟨t,_,rfl⟩
      exact ⟨⟨_,mem_univ _,rfl⟩,(w_up_left h _ _).mpr rfl⟩
  rw [e,card_image_of_injective,card_univ]
  · exact ZMod.card 2
  · intro x y he
    exact congrArg Prod.snd (w_up_inj h he)

lemma w_degrees {H : Finset WLine} (hs : H ⊆ wBase) (a : WVec) (s : WBit) :
    wDeg (wOver H) (wLift a s) = (wStar H a).card * 2 := by
  have e :
      ((wOver H).filter fun L => wLift a s ∈ L) =
      ((wB.filter fun L => wLift a s ∈ L).filter fun L => wPr L ∈ wStar H a) := by
    ext L
    simp only [wStar,wOver,mem_filter]
    constructor
    · rintro ⟨⟨hl,hh⟩,hm⟩
      have ht : projectLift (wLift a s) ∈ wPr L := mem_image_of_mem _ hm
      rw [w_proj] at ht
      exact ⟨⟨hl,hm⟩,hh,ht⟩
    · exact fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩
  unfold wDeg
  rw [e,← sum_card_fiberwise_eq_card_filter]
  have ht (l : WLine) (hl : l ∈ wStar H a) :
      ((wB.filter fun L => wLift a s ∈ L).filter fun L => wPr L = l).card = 2 := by
    obtain ⟨hl,ha⟩ := mem_filter.mp hl
    obtain ⟨b,hv,rfl⟩ := w_base_thru (hs hl) ha
    rw [filter_comm]
    exact w_two_lifts hv s
  rw [sum_congr rfl ht,sum_const,smul_eq_mul]

lemma w_point_count {D : Finset WULine} (hd : D.card = 252)
    (hc : ∀ L ∈ D, L.card = 3)
    (hg : ∀ x ∈ D.biUnion id, wDeg D x = 6) : (D.biUnion id).card = 126 := by
  have he : (D.biUnion id).card * 6 = D.card * 3 := by
    calc
      _ = ∑ x ∈ D.biUnion id, wDeg D x := by rw [sum_congr rfl hg,sum_const,smul_eq_mul]
      _ = ∑ x ∈ D.biUnion id, ∑ L ∈ D, if x ∈ L then 1 else 0 := by
        simp only [sum_boole,Nat.cast_id,wDeg]
      _ = ∑ L ∈ D, L.card := by
        rw [sum_comm]
        refine sum_congr rfl ?_
        intro L hL
        rw [sum_boole,Nat.cast_id]
        have eq : ((D.biUnion id).filter fun x => x ∈ L) = L := by
          ext x
          exact mem_filter.trans (and_iff_right_of_imp fun hx =>
            mem_biUnion.mpr ⟨L,hL,hx⟩)
        rw [eq]
      _ = _ := by rw [sum_congr rfl hc,sum_const,smul_eq_mul]
  omega

lemma w_no_iso (D : Finset WULine) (h : (D.biUnion id).card = 126) (E : Finset WLine) :
    ¬ incidenceIsomorphic D E := by
  rintro ⟨e,_⟩
  have he := Fintype.card_congr e
  rw [Fintype.card_coe,Fintype.card_coe,h] at he
  have hu := card_le_univ (E.biUnion id)
  rw [w_card_V] at hu
  omega

lemma w_support_result {H : Finset WLine} (h : classicalHexagon H)
    (f : WVec → WBit) (hf : violatedContexts wBase f = H) :
    let D := violatedContexts wB (f ∘ projectLift)
    D = wOver H ∧ D.card = 252 ∧ (D.biUnion id).card = 126 ∧
    (∀ L ∈ D, L.card = 3) ∧
    (∀ p ∈ D.biUnion id, wDeg D p = 6) ∧
    ¬ incidenceIsomorphic D (violatedContexts allAffineContexts f) := by
  have hh := w_lower f
  rw [hf] at hh
  obtain ⟨hcard,hr⟩ := w_regular h hh
  have hs := w_base_h h
  have hd : (wOver H).card = 252 := by rw [w_over_card hs,hcard]
  have hc (L : WULine) (hl : L ∈ wOver H) : L.card = 3 :=
    (w_up_basic (mem_filter.mp hl).1).1
  have hg (x : WUp) (hx : x ∈ (wOver H).biUnion id) : wDeg (wOver H) x = 6 := by
    obtain ⟨L,hL,hm⟩ := mem_biUnion.mp hx
    obtain ⟨hn,he⟩ := (w_up_basic (mem_filter.mp hL).1).2.1 x hm
    have hp : projectLift x ∈ pauliPoints 3 := mem_erase.mpr ⟨hn,mem_univ _⟩
    rw [he,w_degrees hs,hr _ hp]
  have hp := w_point_count hd hc hg
  dsimp only
  rw [w_support,hf]
  exact ⟨rfl,hd,hp,hc,hg,w_no_iso _ hp _⟩

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  rw [← w_B_eq,← w_base_eq]
  have hbase := w_min wBase 63 w_lower wRef w_attain
  exact ⟨w_B_card, by rw [w_B_min,hbase], w_B_min, fun _ hl => w_fiber hl,
    fun _ h f hf => w_support_result h f hf⟩
