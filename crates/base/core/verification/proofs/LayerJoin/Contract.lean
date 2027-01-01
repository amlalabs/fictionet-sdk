module
public import FictionetCore
public import LayerRfc
public import LayerRfc.Resolution
public import LayerDeferred
@[expose] public section

/-! # What the joins need of a part, and the facts about slices they share

`Lawful` and `Answers` are read off `Calls.MeetsRfc`; `ChainIngress.lean` joins parts by them. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

/-! ## What the joins need of a part -/

section Contract

variable {S Bl Ab Rq Rd Rf Ur Q A N K : Type}

/-- After `arrive` answered `Held`, from a state `Inv` relates to what
crossed `h`: letting the unit go keeps `Inv` with nothing crossing; the
record `held` gives, handed up, keeps it with the record handed; refused by
a refusal that holds it (`backUp`), keeps it with the refusal taken. -/
structure HeldOn (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (backUp : Ur → Ab → Prop)
    (Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop) (s : S)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (now : U64) : Prop where
  drop : ∃ s', m.HoldsInst.release s now none = ok s' ∧ Inv s' (h ++ [.released])
  held : ∃ o, m.held s = ok o ∧ ∀ x, o = some x →
    (∃ s', m.HoldsInst.release s now none = ok s' ∧ Inv s' (h ++ [.up (.record x)])) ∧
    ∀ why, backUp why x → ∃ k, m.held_refused s why = ok k ∧
      ∃ s', m.HoldsInst.release s now (some k) = ok s' ∧
        Inv s' (h ++ [.up (.record x), .above (.refusal why)])

/-- The records a layer's arrival is stated for: every record, or those
with the boundary evidence the layer declares (`MeetsRfc.arrivalEvidence`). -/
def evidenceOk {Bl : Type} : Option (Bl → Prop) → Bl → Prop
  | none => fun _ => True
  | some evidence => evidence

/-- A statement made for the records with the declared evidence holds of a
record that has it. -/
theorem withArrivalEvidence_apply {Bl : Type} {ev : Option (Bl → Prop)} {b : Bl} {P : Prop}
    (okb : evidenceOk ev b) (h : withArrivalEvidence ev b P) : P := by
  cases ev with
  | none => exact h
  | some E => exact h okb

/-- Every record a layer has handed up, in every state `Inv` relates, is one
`ok` holds of: the lower layer's side of a join whose upper layer states its
arrivals only for records with evidence. -/
def HandsOff {S Bl Ab Rq Ur Rd Rf Q A N : Type}
    (Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop) (ok : Ab → Prop) : Prop :=
  ∀ s h x, Inv s h → Ev.up (.record x) ∈ h → ok x

/-- `x` is what an arrival at a layer hands up: its answer, or the record of the unit it then holds. -/
def HandedIn {S Bl Ab Rf Ur Rq Rd N K : Type} (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (s : S) (now : U64)
    (b : Bl) (x : Ab) : Prop :=
  ∃ a s', m.arrive s now b = ok (a, s') ∧ (a = .Up x ∨ a = .Held ∧ m.held s' = ok (some x))

/-- An arrival hands up one record at most. -/
theorem HandedIn.unique {S Bl Ab Rf Ur Rq Rd N K : Type} {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {s : S} {now : U64}
    {b : Bl} {x y : Ab} (one : HandedIn m s now b x) (two : HandedIn m s now b y) : x = y := by
  obtain ⟨_, _, run, one⟩ := one
  obtain ⟨_, _, again, two⟩ := two
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans again))
  rcases one with rfl | ⟨rfl, one⟩ <;> rcases two with two | ⟨two, held⟩
  · exact layer.Arrival.Up.inj two
  · cases two
  · cases two
  · exact Option.some.inj (Result.ok_injective (one.symm.trans held))

/-- What an arrival's answer hands up. -/
def handedUp {Ab Rf A N : Type} : layer.Arrival Ab Rf → List (Told Ab A N)
  | .Up x => [.record x]
  | _ => []

/-- `told` is what the layer `up` hands up of the record that an arrival at `lo` hands it, if it hands one. -/
def HandsOn {L U Bl Ab Ab' Rf Ur Ur' Rq Rq' Rd N KL KU A : Type} (lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL)
    (up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU) (l : L) (u : U) (now : U64) (b : Bl) (told : List (Told Ab' A N)) :
    Prop :=
  (∀ x, ¬ HandedIn lo l now b x) ∧ told = [] ∨
    ∃ x a u', HandedIn lo l now b x ∧ up.arrive u now x = ok (a, u') ∧ told = handedUp a

theorem HandsOn.kept {L U Bl Ab Ab' Rf Ur Ur' Rq Rq' Rd N KL KU A : Type} {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU} {l l' : L} {u : U} {now : U64} {b : Bl} {a : layer.Arrival Ab Rf}
    (run : lo.arrive l now b = ok (a, l')) (up_ : ∀ x, a ≠ .Up x) (held : a ≠ .Held) :
    HandsOn (A := A) lo up l u now b [] := by
  refine .inl ⟨fun x ⟨_, _, ran, handed⟩ => ?_, rfl⟩
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Aeneas.Std.Result.ok_injective (run.symm.trans ran))
  exact handed.elim (up_ x) (held ·.1)

theorem withArrivalEvidence_map {S : Type} {ev : Option (S → Prop)} {s : S} {P Q : Prop}
    (imp : P → Q) (before : withArrivalEvidence ev s P) : withArrivalEvidence ev s Q := by
  cases ev with
  | none => exact imp before
  | some _ => exact fun evidence => imp (before evidence)

/-- Every call of `m` and its API returns, and from a state `Inv` relates
to what crossed `h`, it brings the layer to a state `Inv` relates to `h`
grown by what the call passed; a record from below is taken, or left only
with the answer `Done`; a unit the layer holds (`Held`) goes on as
`HeldOn` says; a refusal holds the record refused; a refusal from below of
a unit it wrapped is handed up as its `forward_refusal` makes it; lengths answered are at
most `bound`. A chain's arrival may also log records its join let go
(`Ev.lost`); a single layer's logs none. A join's `prepare` may defer one
of its parts' outputs inside (`inside s now`: the layer below the upper part
answered `Later` and the join called that part's `deferred`); it then logs
that part's deferral at `now`, and only then (`GrownOnly`). A single layer
defers nothing inside (`inside` is `False`) and logs none.
`wrap` leaves the unit as it is, but for the first `fills` octets, which the
layer completes (`MeetsRfc`'s `fills`); a layer that names none changes no
octet of any unit (`Lawful.keeps_unit`). -/
structure Lawful (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (api : Api S Q A) (bound : Nat)
    (back : Rf → Bl → Prop) (backUp : Ur → Ab → Prop)
    (Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (sized : Rq → Nat → Prop := fun _ _ => True)
    (sizedDown : Rd → Nat → Prop := fun _ _ => True)
    (okT : U64 → Prop := fun _ => True) (inside : S → U64 → Prop := fun _ _ => False)
    (arrivalOk : Bl → Prop := fun _ => True)
    (headerEvidence : Option (S → Prop) := none) (fills : Option (Rq → Nat) := none) : Prop where
  arrive : ∀ {s h} (now : U64), okT now → ∀ (b : Bl), arrivalOk b → Inv s h →
    ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands back b a ∧
      ((∃ ls : List (Told Ab A N),
          (a ≠ .Held → Inv s' (h ++ .below b :: answer a ++ ls.map Ev.lost)) ∧
          (a = .Held → HeldOn m backUp Inv s' (h ++ .below b :: answer a ++ ls.map Ev.lost) now)) ∨
        (a = .Done ∧ Inv s' (h ++ [.offered b])))
  pull : ∀ {s h} (now : U64), okT now → Inv s h →
    ∃ p s', m.pull s now = ok (p, s') ∧ Inv s' (h ++ pulled p)
  call : ∀ {s h} (now : U64), okT now → ∀ (q : Q), api.admits s q → Inv s h →
    ∃ x s', api.call s now q = ok (x, s') ∧ Inv s' (h ++ [.above (.call q), .up (.answer x)])
  header : ∀ {s h} (rq : Rq), Inv s h → withArrivalEvidence headerEvidence s (∃ o prepared,
    m.LayerInst.header s rq = ok (o, prepared) ∧ Inv prepared h ∧
    m.LayerInst.header prepared rq = ok (o, prepared) ∧
    (∀ hd, o = .Now hd → hd.len.val ≤ bound ∧ hd.least.val ≤ bound ∧
      (∀ (now : U64), okT now → ∀ (out : Slice U8), hd.len.val ≤ out.length →
        sized rq (out.length - hd.len.val) →
        ∃ s' out', m.LayerInst.wrap prepared now rq out = ok (s', out') ∧ out'.length = out.length ∧
          out'.val.drop (hd.len.val + fills.elim 0 (· rq)) = out.val.drop (hd.len.val + fills.elim 0 (· rq)) ∧
          sizedDown hd.requested (pad hd.least.val out'.val).length ∧
          Inv s' (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
            .down (.unit hd.requested (pad hd.least.val out'.val))])) ∧
      ∀ (f : N) (selected : Bool), ∃ g, headerRefusal m.LayerInst prepared hd.len selected f = ok g ∧ ∀ (now : U64), okT now →
        Inv prepared (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f,
          .up (.never g)])) ∧
    ∀ f, o = .Never f → ∀ (now : U64), okT now →
      Inv prepared (h ++ [.above (.request rq), .up (.never f)]))
  want : ∀ {s h} (now : U64), okT now → ∀ (rq : Rq), Inv s h →
    ∃ s', m.LayerInst.want s now rq = ok s' ∧ Inv s' h
  prepare : ∀ {s h} (now : U64), okT now → Inv s h → ∃ o s' h',
    m.LayerInst.prepare s now = ok (o, s') ∧ GrownOnly (inside s now) (callTime now) h h' ∧ Inv s' h' ∧
    ∀ hd, o = some hd → hd.len.val ≤ bound ∧ sizedDown hd.requested hd.len.val ∧
      (∀ out : Slice U8, out.length = hd.len.val →
        ∃ s'' out', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
          Inv s'' (h' ++ [.down (.unit hd.requested out'.val)])) ∧
      (∀ f : N, ∃ s'', m.LayerInst.unsent s' now f = ok s'' ∧
        Inv s'' (h' ++ [.down (.request hd.requested), .unsent f])) ∧
      (∃ s'', m.LayerInst.deferred s' now = ok s'' ∧ Inv s'' (h' ++ [.deferred (callTime now)]))
  unblocked : ∀ {s h}, Inv s h → ∃ s', m.LayerInst.unblocked s = ok s' ∧ Inv s' h
  wake : ∀ {s h}, Inv s h → ∃ w, m.LayerInst.wake s = ok w

/-- What the layer below fills of a unit lies in the header that `up` put in front of it, or in what `up` fills of its
own unit. -/
def FillsHeader (up : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (P : S → Prop) (below : Option (Rd → Nat))
    (fills : Option (Rq → Nat)) : Prop :=
  ∀ s s' rq hd, P s → up.LayerInst.header s rq = ok (.Now hd, s') →
    below.elim 0 (· hd.requested) ≤ hd.len.val + fills.elim 0 (· rq)

/-- A layer that fills nothing meets it under every layer. -/
theorem FillsHeader.none {up : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {P : S → Prop} {fills : Option (Rq → Nat)} :
    FillsHeader up P .none fills := fun _ _ _ _ _ _ => Nat.zero_le _

/-- Where nothing is said of the unit's octets, nothing is asked (`Lawful.anyUnit`). -/
theorem FillsHeader.any {up : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {P : S → Prop} :
    FillsHeader up P (some fun _ => Usize.max) (some fun _ => Usize.max) := fun _ _ _ _ _ _ => Nat.le_add_left ..

section Fills

variable {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A} {bound : Nat} {back : Rf → Bl → Prop}
  {backUp : Ur → Ab → Prop} {Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop} {sized : Rq → Nat → Prop}
  {sizedDown : Rd → Nat → Prop} {okT : U64 → Prop} {inside : S → U64 → Prop} {arrivalOk : Bl → Prop}
  {headerEvidence : Option (S → Prop)} {fills : Option (Rq → Nat)}

/-- The laws that say nothing of a unit's octets: no buffer has more than `Usize.max`. -/
theorem Lawful.anyUnit (laws : Lawful m api bound back backUp Inv sized sizedDown okT inside arrivalOk headerEvidence fills) :
    Lawful m api bound back backUp Inv sized sizedDown okT inside arrivalOk headerEvidence (some fun _ => Usize.max) :=
  { laws with
    header := fun rq inv => withArrivalEvidence_map (fun ⟨o, prepared, ran, kept, again, now_, never⟩ =>
      ⟨o, prepared, ran, kept, again, fun hd is =>
        let ⟨len, least, wraps, refuses⟩ := now_ hd is
        ⟨len, least, fun now time out fits size =>
          let ⟨s', out', wrote, length, _, rest⟩ := wraps now time out fits size
          have most : out.val.length ≤ Usize.max := out.property
          have same : out'.val.length = out.val.length := length
          ⟨s', out', wrote, length, by
            rw [List.drop_eq_nil_of_le (by simp only [Option.elim]; omega),
              List.drop_eq_nil_of_le (by simp only [Option.elim]; omega)], rest⟩, refuses⟩, never⟩) (laws.header rq inv) }

/-- **A unit of which nothing is to be filled goes on octet for octet**: every unit of a layer without `fills`, and a
unit without options of the IP layer. -/
theorem Lawful.keeps_unit (laws : Lawful m api bound back backUp Inv sized sizedDown okT inside arrivalOk (fills := fills))
    {s prepared s' : S} {h} {rq : Rq} {hd : layer.Header Rd} {now : U64} {out out' : Slice U8} (inv : Inv s h)
    (whole : fills.elim 0 (· rq) = 0) (header : m.LayerInst.header s rq = ok (.Now hd, prepared)) (time : okT now)
    (fits : hd.len.val ≤ out.length) (size : sized rq (out.length - hd.len.val))
    (wrote : m.LayerInst.wrap prepared now rq out = ok (s', out')) :
    out'.val.drop hd.len.val = out.val.drop hd.len.val := by
  obtain ⟨_, _, ran, _, _, now_, _⟩ := laws.header rq inv
  cases Result.ok_injective (ran.symm.trans header)
  obtain ⟨_, _, ran, _, kept, _⟩ := (now_ hd rfl).2.2.1 now time out fits size
  cases Result.ok_injective (ran.symm.trans wrote)
  rwa [whole] at kept

end Fills

/-- Right after an arrival `m` handed up, a refusal from above that holds
the record handed up (`backUp`) returns and is taken as an input from
above. -/
structure Answers (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (backUp : Ur → Ab → Prop)
    (Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (okT : U64 → Prop := fun _ => True) (arrivalOk : Bl → Prop := fun _ => True) : Prop where
  refused : ∀ {s h s'} (now : U64), okT now → ∀ (b : Bl) (x : Ab) (why : Ur), arrivalOk b →
    Inv s h → m.arrive s now b = ok (.Up x, s') → backUp why x →
    ∃ s'', m.refused s' now why = ok s'' ∧
      Inv s'' (h ++ [.below b, .up (.record x), .above (.refusal why)])
  pulled : ∀ {s h s'} (now : U64), okT now → ∀ (x : Ab) (why : Ur),
    Inv s h → m.pull s now = ok (.Up x, s') → backUp why x →
    ∃ s'', m.refused s' now why = ok s'' ∧
      Inv s'' (h ++ [.up (.record x), .above (.refusal why)])

variable {E B U W D : Type} {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A}
  {r : Rfc E B U W D} {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
  {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
  {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop} {okT : U64 → Prop}

/-- `HeldThen` of the form gives `HeldOn` on the states related to some
log. -/
theorem HeldThen.on {s : S} {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64}
    (k : HeldThen m r backUp Rel s l h now) :
    HeldOn m backUp (fun s h => ∃ l, Rel s l h) s h now where
  drop := by
    obtain ⟨s', es, e, r', -⟩ := k.drop
    exact ⟨s', e, _, r'⟩
  held := by
    obtain ⟨o, e, ko⟩ := k.held
    refine ⟨o, e, fun x hx => ?_⟩
    obtain ⟨⟨s', es, e', r', -⟩, kr⟩ := ko x hx
    refine ⟨⟨s', e', _, r'⟩, fun why hw => ?_⟩
    obtain ⟨k', ek, s'', es', er, r'', -⟩ := kr why hw
    exact ⟨k', ek, s'', er, _, r''⟩

/-- A layer that meets its RFC spec is lawful on the states related to
some log. -/
theorem MeetsRfc.lawful {al : Bool} {ev : Option (Bl → Prop)} {fills : Option (Rq → Nat)}
    (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown al ev fills) :
    Lawful m api bound back backUp (fun s h => ∃ l, Rel s l h) sized sizedDown
      (fun _ => True) (fun _ _ => False) (evidenceOk ev) (fills := fills) where
  arrive := by
    rintro s h now - b okb ⟨l, rel⟩
    obtain ⟨a, s', e, hb, k⟩ := withArrivalEvidence_apply okb (hm.arrive now b rel)
    refine ⟨a, s', e, hb, ?_⟩
    rcases k with ⟨es, r', -, -, hk, -⟩ | ⟨da, -, -, es, r', -⟩
    · refine Or.inl ⟨[], fun hne => ⟨_, by simpa using r' hne⟩, fun ha => ?_⟩
      have := (hk ha).on
      subst ha
      simpa [answer] using this
    · exact Or.inr ⟨da, _, r'⟩
  pull := by
    rintro s h now - ⟨l, rel⟩
    obtain ⟨p, s', es, e, r', -⟩ := hm.pull now rel
    exact ⟨p, s', e, _, r'⟩
  call := by
    rintro s h now - q ha ⟨l, rel⟩
    obtain ⟨x, s', es, e, r', -⟩ := hm.call now q ha rel
    exact ⟨x, s', e, _, r'⟩
  header := by
    rintro s h rq ⟨l, rel⟩
    obtain ⟨o, prepared, e, relPrepared, stable, k, -, kn⟩ := hm.header rq rel
    refine ⟨o, prepared, e, ⟨l, relPrepared⟩, stable, fun hd ho => ?_, fun f ho now _ => ?_⟩
    · obtain ⟨bd, bl, k, ku⟩ := k hd ho
      refine ⟨bd, bl, fun now _ out hl hsz => ?_, fun f selected => ?_⟩
      · obtain ⟨s', out', es, ew, l', d', sd', r', -⟩ := k now out hl hsz
        exact ⟨s', out', ew, l', d', sd', _, r'⟩
      · obtain ⟨g, eg, kg⟩ := ku f selected
        refine ⟨g, eg, fun now _ => ?_⟩
        obtain ⟨es, r', -⟩ := kg now
        exact ⟨_, r'⟩
    · obtain ⟨es, r', -⟩ := kn f ho now
      exact ⟨_, r'⟩
  want := by
    rintro s h now - rq ⟨l, rel⟩
    obtain ⟨s', es, e, r', -⟩ := hm.want now rq rel
    exact ⟨s', e, _, r'⟩
  prepare := by
    rintro s h now - ⟨l, rel⟩
    obtain ⟨o, s', es, e, r', -, k, -⟩ := hm.prepare now rel
    refine ⟨o, s', h, e, .refl h, ⟨_, r'⟩, fun hd ho => ?_⟩
    obtain ⟨bd, sd, -, k, ku, kd⟩ := k hd ho
    refine ⟨bd, sd, fun out hl => ?_, fun f => ?_, ?_⟩
    · obtain ⟨s'', out', es', ee, l', r'', -⟩ := k out hl
      exact ⟨s'', out', ee, l', _, r''⟩
    · obtain ⟨s'', es', eu, r'', -⟩ := ku f
      exact ⟨s'', eu, _, r''⟩
    · obtain ⟨s'', es', ed, ⟨r'', -⟩, -⟩ := kd
      exact ⟨s'', ed, _, r''⟩
  unblocked := by
    rintro s h ⟨l, rel⟩
    obtain ⟨s', e, r'⟩ := hm.unblocked rel
    exact ⟨s', e, l, r'⟩
  wake := by
    rintro s h ⟨l, rel⟩
    obtain ⟨w, e, -⟩ := hm.wake rel
    exact ⟨w, e⟩

/-- A layer that meets its RFC spec takes a refusal of what it handed up. -/
theorem MeetsRfc.answers {al : Bool} {ev : Option (Bl → Prop)} {fills : Option (Rq → Nat)}
    (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown al ev fills) :
    Answers m backUp (fun s h => ∃ l, Rel s l h) (fun _ => True) (evidenceOk ev) where
  refused := by
    rintro s h s' now - b x why okb ⟨l, rel⟩ ea hb
    obtain ⟨a, s₁, e, -, k⟩ := withArrivalEvidence_apply okb (hm.arrive now b rel)
    rw [ea] at e
    simp only [ok.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rcases k with ⟨es, -, -, -, -, k⟩ | ⟨c, -⟩
    · obtain ⟨s'', es', er, r'', -⟩ := k x rfl why hb
      exact ⟨s'', er, _, by simpa [answer] using r''⟩
    · cases c
  pulled := by
    rintro s h s' now - x why ⟨l, rel⟩ ep hb
    obtain ⟨p, s₁, es, e, -, -, -, k⟩ := hm.pull now rel
    rw [ep] at e
    simp only [ok.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨s'', es', er, r'', -⟩ := k x rfl why hb
    exact ⟨s'', er, _, r''⟩

end Contract

/-! ## Facts about the translated slices and lengths -/

section Facts

theorem spec_ok {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem usize_add {x y : Usize} (h : x.val + y.val ≤ Usize.max) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  spec_ok (Usize.add_spec h)

theorem index_from (out : Slice U8) (n : Usize) (h : n.val ≤ out.length) :
    ∃ back : Slice U8 → Slice U8, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
      { start := n } out = ok (out.drop n, back) ∧
      ∀ s2 : Slice U8, (back s2).val = out.val.setSlice! n.val s2.val := by
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
  split_ifs with c
  · exact ⟨_, rfl, fun s2 => by simp⟩
  · exact absurd (by scalar_tac) c

theorem setSlice_drop {α : Type} (l s : List α) (n : Nat) (hs : s.length = l.length - n)
    (hn : n ≤ l.length) : (l.setSlice! n s).drop n = s := by
  unfold List.setSlice!
  have hk : min s.length (l.length - n) = s.length := by omega
  simp only [hk, List.append_assoc]
  rw [List.drop_left' (by simp; omega), List.take_of_length_le (le_refl _),
    List.drop_eq_nil_of_le (by omega), List.append_nil]

theorem index_range_mut (out : Slice U8) (a b : Usize) (h : a.val ≤ b.val ∧ b.val ≤ out.length) :
    ∃ (sub : Slice U8) (back : Slice U8 → Slice U8),
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut { start := a, «end» := b } out =
        ok (sub, back) ∧ sub.val = out.val.slice a.val b.val ∧
      ∀ s2 : Slice U8, (back s2).val = out.val.setSlice! a.val s2.val := by
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut
  split_ifs with c
  · exact ⟨_, _, rfl, by simp, fun s2 => by simp⟩
  · exact absurd ⟨by scalar_tac, by scalar_tac⟩ c

theorem index_to_mut (out : Slice U8) (b : Usize) (h : b.val ≤ out.length) :
    ∃ (sub : Slice U8) (back : Slice U8 → Slice U8),
      core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := b } out =
        ok (sub, back) ∧ sub.val = out.val.slice 0 b.val ∧
      ∀ s2 : Slice U8, (back s2).val = out.val.setSlice! 0 s2.val := by
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
  split_ifs with c
  · exact ⟨_, _, rfl, by simp, fun s2 => by simp⟩
  · exact absurd (by scalar_tac) c

theorem fill_zero (s : Slice U8) : ∃ z : Slice U8,
    core.slice.Slice.fill core.clone.CloneU8 s 0#u8 = ok z ∧ z.val = List.replicate s.length 0#u8 := by
  obtain ⟨z, e, -, hz⟩ := spec_ok (core.slice.Slice.fill.spec core.clone.CloneU8 s 0#u8
    (by simp [liftFun1]))
  exact ⟨z, e, hz⟩

theorem setSlice_eq {α : Type} {l s : List α} {n : Nat} (h : n + s.length ≤ l.length) :
    l.setSlice! n s = l.take n ++ s ++ l.drop (n + s.length) := by
  unfold List.setSlice!
  have hk : min s.length (l.length - n) = s.length := by omega
  simp only [hk, List.take_of_length_le (le_refl _)]

theorem pad_eq_of {a b : Nat} {o : List U8} (h : a = b ∨ (b ≤ a ∧ a ≤ o.length)) :
    pad a o = pad b o := by
  rcases h with rfl | ⟨h₁, h₂⟩
  · rfl
  · rw [pad_of_le h₂, pad_of_le (by omega)]

end Facts

end Calls
end Machines
