import Canon.QEDCountsConnected

/-!
# Flavours count closed loops

For fixed fermion edges the flavours of the vertices are arbitrary on each
closed loop and `0` on the open lines. With `k + 1` flavours their number is
therefore `(k + 1) ^ l` for `l` closed loops, which is `flavours_card`. A sum
over flavoured flows is a polynomial in `k + 1` whose coefficients count
flows by closed loops.

`alternates_iff` says that the colouring in the definition of an allowed flow
exists if and only if every closed loop has an even number of vertices.
`connections_loops` is the same sum over connected contractions.
-/

namespace Canon.QEDCounts

open CycleSymmetry (Bij Size)
open QuarticCounts

variable {V I O : Type}

namespace Fermion

/-- A set of vertices, together with all legs or none, that no fermion edge leaves
or enters. -/
def Invariant (e : Bij (V ⊕ I) (V ⊕ O)) (s : V → Bool) (legs : Bool) : Prop :=
  ∀ x, Sum.elim s (fun _ => legs) (e x) = Sum.elim s (fun _ => legs) x

/-- The vertex lies on a line that ends at an external leg. -/
def Open (e : Bij (V ⊕ I) (V ⊕ O)) (v : V) : Prop := ∀ s b, Invariant e s b → s v = b

/-- No invariant set separates vertices of the same line or loop. -/
def linked (e : Bij (V ⊕ I) (V ⊕ O)) : Setoid { v // ¬Open e v } where
  r v w := ∀ s b, Invariant e s b → s v.val = s w.val
  iseqv := ⟨fun _ _ _ _ => rfl, fun h s b i => (h s b i).symm, fun h h' s b i =>
    (h s b i).trans (h' s b i)⟩

/-- The closed loops of vertices. -/
abbrev Loops (e : Bij (V ⊕ I) (V ⊕ O)) : Type := Quotient (linked e)

variable {k : Nat}

/-- The flavours that are constant along the edges. -/
abbrev Flavours (k : Nat) (e : Bij (V ⊕ I) (V ⊕ O)) : Type :=
  { c : V → Fin (k + 1) // ∀ x, paint c (e x) = paint c x }

private theorem level {e : Bij (V ⊕ I) (V ⊕ O)} (c : Flavours k e) (a : Fin (k + 1)) :
    Invariant e (fun v => decide (c.val v = a)) (decide (0 = a)) := by
  have elim {L : Type} (x : V ⊕ L) : Sum.elim (fun v => decide (c.val v = a))
      (fun _ => decide (0 = a)) x = decide (paint c.val x = a) := by cases x <;> rfl
  intro x
  rw [elim, elim, c.property]

private theorem step {e : Bij (V ⊕ I) (V ⊕ O)} {v w : V} (h : e (.inl v) = .inl w) {s : V → Bool}
    {b : Bool} (i : Invariant e s b) : s w = s v := by
  have := i (.inl v)
  rwa [h] at this

open Classical in
/-- A choice of flavours is a flavour for each closed loop. -/
noncomputable def flavourBij (e : Bij (V ⊕ I) (V ⊕ O)) : Bij (Flavours k e) (Loops e → Fin (k + 1)) where
  toFun c := Quotient.lift (fun v => c.val v.val) fun v w h => by
    have := h _ _ (level c (c.val v.val))
    exact (by simpa using this : c.val w.val = c.val v.val).symm
  inv g := ⟨fun v => if h : Open e v then 0 else g (Quotient.mk _ ⟨v, h⟩), fun x => by
    have move {v w : V} (h : e (.inl v) = .inl w) :
        (if h : Open e w then 0 else g (Quotient.mk _ ⟨w, h⟩)) =
          if h : Open e v then 0 else g (Quotient.mk _ ⟨v, h⟩) := by
      have iff : Open e w ↔ Open e v := forall_congr' fun s => forall_congr' fun b =>
        forall_congr' fun i => by rw [step h i]
      by_cases hv : Open e v
      · rw [dite_eq_left hv, dite_eq_left (iff.mpr hv)]
      · have hw := fun h => hv (iff.mp h)
        rw [dite_eq_right hv, dite_eq_right hw]
        exact congrArg g (Quotient.sound fun s b i => step h i)
    have leg {v : V} (h : Open e v) :
        (if h : Open e v then (0 : Fin (k + 1)) else g (Quotient.mk _ ⟨v, h⟩)) = 0 := dite_eq_left h
    cases hx : e x with
    | inl w => cases x with
      | inl v => exact move hx
      | inr i =>
        have : Open e w := fun s b inv => by
          have := inv (.inr i)
          rwa [hx] at this
        exact leg this
    | inr o => cases x with
      | inl v =>
        have : Open e v := fun s b inv => by
          have := inv (.inl v)
          rw [hx] at this
          exact this.symm
        exact (leg this).symm
      | inr i => rfl⟩
  left c := Subtype.ext (funext fun v => by
    by_cases h : Open e v
    · have := h _ _ (level c 0)
      exact (dite_eq_left h).trans (by simpa using this : c.val v = 0).symm
    · exact dite_eq_right h)
  right g := funext fun q => by
    obtain ⟨v, rfl⟩ := q.exists_rep
    exact dite_eq_right v.property

/-- **Closed loops.** A diagram with `l` closed loops has `(k + 1) ^ l` flavours. -/
theorem flavours_card {e : Bij (V ⊕ I) (V ⊕ O)} {l : Nat} (loops : Size (Loops e) l) :
    Size (Flavours k e) ((k + 1) ^ l) := by
  obtain ⟨r⟩ := loops
  have names : Bij (Loops e → Fin (k + 1)) (Fin l → Fin (k + 1)) :=
    { toFun := fun g i => g (r.inv i)
      inv := fun g q => g (r q)
      left := fun g => funext fun q => congrArg g (r.left q)
      right := fun g => funext fun i => congrArg g (r.right i) }
  exact Size.via ((flavourBij e).trans names) (Size.power (Size.fin _) l)

/-! ## Loops of even length -/

variable {e : Bij (V ⊕ I) (V ⊕ O)}

/-- The vertex lies on this closed loop. -/
def On (q : Loops e) (v : V) : Prop := ∃ h : ¬Open e v, Quotient.mk (linked e) ⟨v, h⟩ = q

private theorem On.next {q : Loops e} {v : V} (on : On q v) :
    ∃ w, e (.inl v) = .inl w ∧ On q w := by
  obtain ⟨closed, rfl⟩ := on
  cases h : e (.inl v) with
  | inr o =>
    refine absurd (fun s b inv => ?_) closed
    have := inv (.inl v)
    rw [h] at this
    exact this.symm
  | inl w =>
    exact ⟨w, rfl, fun o => closed fun s b i => (step h i).symm.trans (o s b i),
      Quotient.sound fun s b i => step h i⟩

private theorem On.unique {p q : Loops e} {v : V} (hp : On p v) (hq : On q v) : p = q := by
  obtain ⟨_, rfl⟩ := hp
  obtain ⟨_, rfl⟩ := hq
  rfl

private theorem vanish {A : Type} [Listed A] {f : A → Int} (nonneg : ∀ x, 0 ≤ f x)
    (zero : total f = 0) (x : A) : f x = 0 := by
  obtain ⟨l, nodup, mem⟩ := ‹Listed A›
  rw [total_list nodup mem] at zero
  have pos (l : List A) : 0 ≤ (l.map f).sum := by
    induction l with
    | nil => exact Int.le_refl _
    | cons a l ih => rw [List.map_cons, List.sum_cons]; have := nonneg a; omega
  have all (l : List A) (h : (l.map f).sum = 0) : ∀ x ∈ l, f x = 0 := by
    induction l with
    | nil => exact nofun
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons] at h
      have := nonneg a
      have := pos l
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact ih (by omega) x hx
  exact all l zero x (mem x)

variable [Listed V] [Listed I] [Listed O]

/-- A finite set that no edge leaves is not entered either. -/
private theorem invariant_of_forward {s : V → Bool}
    (h : ∀ v, s v = true → ∃ w, e (.inl v) = .inl w ∧ s w = true) : Invariant e s false := by
  let mark {L : Type} (x : V ⊕ L) : Int := if Sum.elim s (fun _ => false) x = true then 1 else 0
  have size (L : Type) [Listed L] :
      total (mark (L := L)) = total fun v => if s v = true then (1 : Int) else 0 := by
    have legs : (total fun l : L => mark (.inr l)) = 0 :=
      (total_congr fun l => by simp [mark]).trans total_zero
    rw [total_sum, legs, Int.add_zero]
    rfl
  have balance : (total fun x => mark (e x) + -1 * mark x) = 0 := by
    rw [total_add, total_mul, total_bij e mark, size, size]
    omega
  have gain (x : V ⊕ I) : mark x = 1 → mark (e x) = 1 := by
    intro hx
    cases x with
    | inr i => simp [mark] at hx
    | inl v =>
      have : s v = true := by
        apply Classical.byContradiction
        intro no
        simp [mark, no] at hx
      obtain ⟨w, hw, on⟩ := h v this
      simp [mark, hw, on]
  have value {L : Type} (x : V ⊕ L) : mark x = 0 ∨ mark x = 1 := by
    simp only [mark]
    split <;> simp
  intro x
  have zero := vanish (fun x => by
    rcases value x with h | h
    · rcases value (e x) with h' | h' <;> omega
    · have := gain x h; omega) balance x
  have same : mark (e x) = mark x := by omega
  simp only [mark] at same
  cases a : Sum.elim s (fun _ => false) (e x) <;> cases b : Sum.elim s (fun _ => false) x <;>
    simp [a, b] at same ⊢

/-- The two colours alternate along the edges. -/
def Coloured (e : Bij (V ⊕ I) (V ⊕ O)) (s : V → Bool) : Prop :=
  ∀ v w, e (.inl v) = .inl w → s w = !s v

/-- As many vertices of a loop have one colour as the other. -/
private theorem even_of_coloured {s : V → Bool} (alt : Coloured e s) (q : Loops e) {n : Nat}
    (size : Size { v // On q v } n) : n % 2 = 0 := by
  classical
  let on (v : V) : Bool := decide (On q v)
  have inv : Invariant e on false := invariant_of_forward fun v hv => by
    obtain ⟨w, hw, on⟩ := (of_decide_eq_true hv : On q v).next
    exact ⟨w, hw, decide_eq_true on⟩
  let sign (v : V) : Int := if on v = true then if s v = true then 1 else -1 else 0
  let pad {L : Type} : V ⊕ L → Int := Sum.elim sign fun _ => 0
  have opposite (x : V ⊕ I) : pad x + pad (e x) = 0 := by
    have same := inv x
    rcases x with v | i
    · cases h : e (.inl v) with
      | inr o =>
        rw [h] at same
        simp only [Sum.elim_inr, Sum.elim_inl] at same
        simp [pad, sign, ← same]
      | inl w =>
        rw [h] at same
        simp only [Sum.elim_inl] at same
        simp only [pad, sign, Sum.elim_inl, same, alt v w h]
        cases on v <;> cases s v <;> simp
    · cases h : e (.inr i) with
      | inr o => rfl
      | inl w =>
        rw [h] at same
        simp only [Sum.elim_inr, Sum.elim_inl] at same
        simp [pad, sign, same]
  have zero : total sign = 0 := by
    have sum (L : Type) [Listed L] : total (pad (L := L)) = total sign := by
      rw [total_sum, show (total fun l : L => pad (.inr l)) = 0 from total_zero, Int.add_zero]
      rfl
    have := (total_congr opposite).trans total_zero
    rw [total_add, total_bij e pad, sum, sum] at this
    omega
  have count : card { v // On q v } + -2 *
      (total fun v => if on v = true ∧ s v = false then 1 else 0) = total sign := by
    rw [card_where, ← total_mul, ← total_add]
    refine total_congr fun v => ?_
    have : On q v ↔ on v = true := decide_eq_true_iff.symm
    simp only [sign, this]
    cases on v <;> cases s v <;> simp
  rw [card_size.mpr size, zero] at count
  omega

/-- Cut every loop at one vertex and colour by the parity of the number of
vertices that are still ahead. -/
private theorem coloured_of_even
    (even : ∀ (q : Loops e) (n : Nat), Size { v // On q v } n → n % 2 = 0) :
    ∃ s, Coloured e s := by
  classical
  let base (q : Loops e) : V := (Classical.choose q.exists_rep).val
  have based (q : Loops e) : On q (base q) :=
    ⟨(Classical.choose q.exists_rep).property, Classical.choose_spec q.exists_rep⟩
  let Step (v w : V) : Prop := e (.inl v) = .inl w ∧ ∀ q, base q ≠ w
  let Ahead (v w : V) : Prop := ∀ T : V → Prop, (∀ x y, Step x y → T x → T y) → T v → T w
  have refl (v : V) : Ahead v v := fun _ _ h => h
  have follow {v w x : V} (h : Ahead v w) (st : Step w x) : Ahead v x :=
    fun T closed h' => closed _ _ st (h T closed h')
  have first {v w x : V} (st : Step v w) (h : Ahead w x) : Ahead v x :=
    fun T closed h' => h T closed (closed _ _ st h')
  have leave {v x : V} (h : Ahead v x) : x = v ∨ ∃ w, Step v w ∧ Ahead w x := by
    refine h (fun x => x = v ∨ ∃ w, Step v w ∧ Ahead w x) ?_ (.inl rfl)
    rintro x y st (rfl | ⟨w, hw, ahead⟩)
    · exact .inr ⟨y, st, refl y⟩
    · exact .inr ⟨w, hw, follow ahead st⟩
  -- The cut graph has no cycle.
  have acyclic {v w : V} (st : Step v w) : ¬Ahead w v := by
    intro back
    let cycle (y : V) : Bool := decide (Ahead y v ∧ Ahead v y)
    have forward (y : V) (hy : cycle y = true) : ∃ z, Step y z ∧ cycle z = true := by
      obtain ⟨to', from'⟩ := of_decide_eq_true hy
      rcases leave to' with rfl | ⟨z, hz, ahead⟩
      · exact ⟨w, st, decide_eq_true ⟨back, first st (refl w)⟩⟩
      · exact ⟨z, hz, decide_eq_true ⟨ahead, follow from' hz⟩⟩
    have inv : Invariant e cycle false := invariant_of_forward fun y hy =>
      (forward y hy).imp fun z h => ⟨h.1.1, h.2⟩
    have here : cycle v = true := decide_eq_true ⟨refl v, refl v⟩
    have closed : ¬Open e v := fun h => absurd (here.symm.trans (h _ _ inv)) (by simp)
    obtain ⟨h, same⟩ := based (Quotient.mk (linked e) ⟨v, closed⟩)
    have reached := (Quotient.exact same cycle false inv).trans here
    have before := inv (e.inv (.inl (base (Quotient.mk (linked e) ⟨v, closed⟩))))
    rw [e.right] at before
    have before := before.symm.trans reached
    cases h : e.inv (.inl (base (Quotient.mk (linked e) ⟨v, closed⟩))) with
    | inr i => rw [h] at before; cases before
    | inl y =>
      rw [h] at before
      obtain ⟨z, hz, _⟩ := forward y before
      have := hz.1
      rw [← h, e.right] at this
      exact hz.2 _ (Sum.inl.inj this)
  let count (v : V) : Int := card { x // Ahead v x }
  have further {v w : V} (st : Step v w) : count v = count w + 1 := by
    have one : (total fun x : V => if x = v then (1 : Int) else 0) = 1 :=
      (total_single v _ fun x ne => ite_eq_right ne).trans (ite_eq_left rfl)
    rw [← one]
    simp only [count, card_where, ← total_add]
    refine total_congr fun x => ?_
    by_cases h : x = v
    · subst h
      simp [refl x, acyclic st]
    · have : Ahead v x ↔ Ahead w x := ⟨fun a => by
        rcases leave a with rfl | ⟨y, hy, ahead⟩
        · exact absurd rfl h
        · rwa [show w = y from Sum.inl.inj (st.1.symm.trans hy.1)], first st⟩
      simp [this, h]
  have whole (q : Loops e) : count (base q) % 2 = 0 := by
    have same (x : V) : Ahead (base q) x ↔ On q x := by
      constructor
      · intro h
        refine h (On q) (fun y z st on => ?_) (based q)
        obtain ⟨z', hz, on⟩ := on.next
        rwa [show z = z' from Sum.inl.inj (st.1.symm.trans hz)]
      · intro on
        have within {y : V} (h : Ahead (base q) y) : On q y := by
          refine h (On q) (fun y z st on => ?_) (based q)
          obtain ⟨z', hz, on⟩ := on.next
          rwa [show z = z' from Sum.inl.inj (st.1.symm.trans hz)]
        have inv : Invariant e (fun y => decide (Ahead (base q) y)) false :=
          invariant_of_forward fun y hy => by
            have ahead := of_decide_eq_true hy
            obtain ⟨z, hz, on⟩ := (within ahead).next
            refine ⟨z, hz, decide_eq_true ?_⟩
            by_cases h : ∃ p, base p = z
            · obtain ⟨p, rfl⟩ := h
              rw [(based p).unique on]
              exact refl _
            · exact follow ahead ⟨hz, fun p hp => h ⟨p, hp⟩⟩
        obtain ⟨h, hx⟩ := on
        obtain ⟨h', hb⟩ := based q
        have := Quotient.exact (hx.trans hb.symm) _ _ inv
        exact of_decide_eq_true (this.trans (decide_eq_true (refl _)))
    obtain ⟨n, size⟩ := exists_size { x // On q x }
    have := even q n size
    have equal : count (base q) = n := by
      rw [← card_size.mpr size]
      simp only [count, card_where, same]
    omega
  have single {v : V} {q : Loops e} (h : e (.inl v) = .inl (base q)) : count v = 1 := by
    have one : (total fun x : V => if x = v then (1 : Int) else 0) = 1 :=
      (total_single v _ fun x ne => ite_eq_right ne).trans (ite_eq_left rfl)
    rw [← one]
    simp only [count, card_where]
    refine total_congr fun x => indicator_congr ⟨fun a => ?_, fun a => a ▸ refl v⟩
    rcases leave a with rfl | ⟨w, st, _⟩
    · rfl
    · exact absurd (Sum.inl.inj (h.symm.trans st.1)) (st.2 q)
  refine ⟨fun v => decide (count v % 2 = 0), fun v w h => ?_⟩
  by_cases cut : ∃ q, base q = w
  · obtain ⟨q, rfl⟩ := cut
    simp [whole q, single h]
  · have := further ⟨h, fun q hq => cut ⟨q, hq⟩⟩
    by_cases even : count w % 2 = 0
    · have : ¬count v % 2 = 0 := by omega
      simp [even, this]
    · have : count v % 2 = 0 := by omega
      simp [even, this]

end Fermion

/-- **Even loops.** A flow is allowed by Furry's rule if and only if every closed
loop has an even number of vertices. -/
theorem alternates_iff [Listed V] [Listed I] [Listed O] {k : Nat} (d : Flow k V I O) :
    d.Alternates ↔ ∀ (q : Fermion.Loops d.next) (n : Nat),
      Size { v // Fermion.On q v } n → n % 2 = 0 :=
  ⟨fun ⟨_, alt⟩ q _ size => Fermion.even_of_coloured alt q size, Fermion.coloured_of_even⟩

/-! ## Sums over flavours -/

/-- The number of closed loops. -/
noncomputable def Fermion.loops [Listed V] (e : Bij (V ⊕ I) (V ⊕ O)) : Nat :=
  Classical.choose (exists_size (Fermion.Loops e))

namespace Contraction

variable {P : Type} {k : Nat} {rule : Rule}

/-- Forget the flavours. -/
def plain (d : Contraction k V I O P) : Contraction 0 V I O P where
  flow := ⟨d.flow.next, fun _ => 0, fun _ => Fin.ext (by omega)⟩
  mate := d.mate
  attached := d.attached

/-- Choose a flavour for every closed loop. -/
def painted (d : Contraction 0 V I O P) (c : Fermion.Flavours k d.flow.next) :
    Contraction k V I O P where
  flow := ⟨d.flow.next, c.val, c.property⟩
  mate := d.mate
  attached := d.attached

theorem painted_allowed (d : Contraction 0 V I O P) (c : Fermion.Flavours k d.flow.next) :
    (d.painted c).Allowed rule ↔ d.Allowed rule := by
  cases rule <;> exact Iff.rfl

theorem painted_connected (d : Contraction 0 V I O P) (c : Fermion.Flavours k d.flow.next) :
    (d.painted c).Connected ↔ d.Connected :=
  ⟨fun h S closed => h S ⟨closed.next, closed.mate⟩, fun h S closed => h S ⟨closed.next, closed.mate⟩⟩

theorem plain_painted (d : Contraction 0 V I O P) (c : Fermion.Flavours k d.flow.next) :
    (d.painted c).plain = d :=
  Contraction.ext (fun _ => rfl) (fun _ => Fin.ext (by omega)) fun _ => rfl

end Contraction

/-- **Resolution by closed loops.** The connected contractions with `k + 1`
flavours are those with one flavour, each with weight `(k + 1) ^ l` for `l`
closed loops. -/
theorem connections_loops [Listed V] [Listed I] [Listed O] {P : Type} [Listed P] (k : Nat)
    (rule : Rule) : connections rule k V I O P =
      total fun d : { d : Contraction 0 V I O P // d.Allowed rule ∧ d.Connected } =>
        (((k + 1) ^ Fermion.loops d.val.flow.next : Nat) : Int) := by
  have fibre (d : { d : Contraction 0 V I O P // d.Allowed rule ∧ d.Connected }) :
      (((k + 1) ^ Fermion.loops d.val.flow.next : Nat) : Int) =
        total fun _ : Fermion.Flavours k d.val.flow.next => 1 :=
    (card_size.mpr (Fermion.flavours_card (Classical.choose_spec
      (exists_size (Fermion.Loops d.val.flow.next))))).symm
  rw [total_congr fibre, ← total_sigma fun _ : Σ d : { d : Contraction 0 V I O P //
    d.Allowed rule ∧ d.Connected }, Fermion.Flavours k d.val.flow.next => 1]
  refine (card_eq (fun x => ⟨x.1.val.painted x.2, (Contraction.painted_allowed ..).mpr x.1.property.1,
    (Contraction.painted_connected ..).mpr x.1.property.2⟩) ?_ ?_).symm
  · rintro ⟨⟨d, hd⟩, c⟩ ⟨⟨d', hd'⟩, c'⟩ h
    have h := congrArg Subtype.val h
    have same : d = d' := by
      rw [← d.plain_painted c, ← d'.plain_painted c']
      exact congrArg Contraction.plain h
    subst same
    have : c = c' := Subtype.ext (congrArg (fun d => d.flow.flavour) h)
    rw [this]
  · rintro ⟨d, allowed, conn⟩
    have back : d.plain.painted ⟨d.flow.flavour, d.flow.keeps⟩ = d := rfl
    refine ⟨⟨⟨d.plain, ?_, ?_⟩, ⟨d.flow.flavour, d.flow.keeps⟩⟩, rfl⟩
    · rw [← d.plain.painted_allowed ⟨d.flow.flavour, d.flow.keeps⟩, back]
      exact allowed
    · rw [← d.plain.painted_connected ⟨d.flow.flavour, d.flow.keeps⟩, back]
      exact conn

end Canon.QEDCounts
