import TcpTrace.Relation

/-!
A decision procedure for `Conforms` that scales to captured bulk transfers,
proved equal to `checkRun`.

`checkRun` recomputes `sndState`, `sentOctets` and `ourFinSeq` from each
side's whole history for every segment, and `sentOctets` is quadratic in the
octets sent, so a connection carrying tens of kilobytes is out of reach of
kernel reduction. Here each side keeps those three values as it goes:

* `snd`: `sndState sendProjection` of the side's history, advanced by
  `sndStep`, whose effect of a sent segment does not depend on the prefix.
* `segs`: the segments `sentOctets` takes octets from, newest first. The
  value `sentOctets` holds for a sequence number is the octet of the oldest
  such segment that covers it (`valueAt_sentOctets`).
* `fin`: `ourFinSeq` of the history.

The histories hold sent events only (the send-only projection), which the
lemmas assume as `NoRx`.
-/

namespace TcpTrace
open TcpProtoSpec

/-! ## Histories with sends only -/

def NoRx (l : List Event) : Prop := ∀ e ∈ l, e.rx? = none

theorem NoRx.append_sent {l : List Event} (h : NoRx l) (b : Bytes) (s : Segment) :
    NoRx (l ++ [sendEvent b s]) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h e he
  · simp at he
    subst he
    rfl

theorem withPrefixAux_snd (acc l : List Event) : (withPrefixAux acc l).map Prod.snd = l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x r ih => simp [withPrefixAux, ih]

theorem mem_withPrefix {l : List Event} {pe : List Event × Event} (h : pe ∈ withPrefix l) :
    pe.2 ∈ l := by
  have := List.mem_map_of_mem (f := Prod.snd) h
  rwa [withPrefix, withPrefixAux_snd] at this

theorem withPrefixAux_append (acc l : List Event) (e : Event) :
    withPrefixAux acc (l ++ [e]) = withPrefixAux acc l ++ [(acc ++ l, e)] := by
  induction l generalizing acc with
  | nil => simp [withPrefixAux]
  | cons x r ih => simp [withPrefixAux, ih]

theorem withPrefix_append (l : List Event) (e : Event) :
    withPrefix (l ++ [e]) = withPrefix l ++ [(l, e)] := by
  simp [withPrefix, withPrefixAux_append]

theorem sndState_append (a : Agreed) (l : List Event) (e : Event) :
    sndState a (l ++ [e]) = sndStep a (sndState a l) (l, e) := by
  unfold sndState
  rw [withPrefix_append, List.foldl_append]
  rfl

/-- A sent segment's effect on the send variables does not read the prefix. -/
theorem sndStep_sent (a : Agreed) (st : SndState) (l : List Event) (t : Tx) :
    sndStep a st (l, .sent t) = sndStep a st ([], .sent t) := rfl

/-! ## The octets `sentOctets` holds -/

/-- The value `sentOctets` holds at `y`, if any. -/
def valueAt (hs : List SentOctet) (y : UInt32) : Option UInt8 :=
  (hs.find? (fun h => h.seq == y)).map (·.value)

/-- `sentOctets`' step for one octet, as the spec writes it. -/
def innerStep (t : Tx) (inside : Bool) (hs : List SentOctet) (i : Nat) : List SentOctet :=
  let y := t.seg.firstDataSeq + UInt32.ofNat i
  let e := t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
  if hs.any (fun h => h.seq == y) then
    hs.map (fun h => if h.seq == y then
      { h with count := h.count + 1, keepUntil := if lt32 h.keepUntil e then e else h.keepUntil }
      else h)
  else hs ++ [{ seq := y, value := t.seg.data.getD i 0,
                count := 1, originalInWindow := inside, keepUntil := e }]

def insideOf (a : Agreed) (pre : List Event) (t : Tx) : Bool :=
  match peerAckWindow a pre with
  | none => false
  | some (ak, w) => (List.range t.seg.data.length).all
      (fun i => inRange32 ak w (t.seg.firstDataSeq + UInt32.ofNat i))

/-- `sentOctets`' step for one log entry, as the spec writes it. -/
def outerStep (a : Agreed) (held : List SentOctet) (pe : List Event × Event) : List SentOctet :=
  match pe.2 with
  | .sent t =>
    if t.seg.header.flags.rst || keepAliveForm (sndState a pe.1) t.seg then held else
    (List.range t.seg.data.length).foldl (innerStep t (insideOf a pe.1 t)) held
  | .received _ =>
    let before := sndState a pe.1
    let after := sndState a (pe.1 ++ [pe.2])
    if lt32 before.una after.una then
      held.filter (fun h => !le32 h.keepUntil after.una)
    else held
  | _ => held

theorem sentOctets_eq (a : Agreed) (tr : List Event) :
    sentOctets a tr = (withPrefix tr).foldl (outerStep a) [] := rfl

/-- A segment `sentOctets` takes octets from: first data sequence number,
data length, data. -/
abbrev Seg := UInt32 × Nat × Bytes

def segStep (a : Agreed) (acc : List Seg) (pe : List Event × Event) : List Seg :=
  match pe.2 with
  | .sent t =>
    if t.seg.header.flags.rst || keepAliveForm (sndState a pe.1) t.seg then acc
    else acc ++ [(t.seg.firstDataSeq, t.seg.data.length, t.seg.data)]
  | _ => acc

/-- The segments `sentOctets` takes octets from, oldest first. -/
def segsOf (a : Agreed) (tr : List Event) : List Seg := (withPrefix tr).foldl (segStep a) []

theorem segsOf_append (a : Agreed) (l : List Event) (e : Event) :
    segsOf a (l ++ [e]) = segStep a (segsOf a l) (l, e) := by
  unfold segsOf
  rw [withPrefix_append, List.foldl_append]
  rfl

def segValue (g : Seg) (y : UInt32) : Option UInt8 :=
  if (y - g.1).toNat < g.2.1 then some (g.2.2.getD (y - g.1).toNat 0) else none

/-- The octet of the oldest segment covering `y`. -/
def lookupSegs : List Seg → UInt32 → Option UInt8
  | [], _ => none
  | g :: rest, y => (segValue g y).or (lookupSegs rest y)

/-- The same, for the segments newest first. -/
def lookupRev : List Seg → UInt32 → Option UInt8
  | [], _ => none
  | g :: rest, y => (lookupRev rest y).or (segValue g y)

theorem lookupSegs_append (l m : List Seg) (y : UInt32) :
    lookupSegs (l ++ m) y = (lookupSegs l y).or (lookupSegs m y) := by
  induction l with
  | nil => simp [lookupSegs]
  | cons g r ih => simp [lookupSegs, ih, Option.or_assoc]

theorem lookupRev_reverse (l : List Seg) (y : UInt32) :
    lookupRev l.reverse y = lookupSegs l y := by
  induction l with
  | nil => rfl
  | cons g r ih =>
    rw [List.reverse_cons]
    have step : ∀ (m : List Seg), lookupRev (m ++ [g]) y = (segValue g y).or (lookupRev m y) := by
      intro m
      induction m with
      | nil => simp [lookupRev]
      | cons h q ihq => simp [lookupRev, ihq, Option.or_assoc]
    rw [step, ih]
    rfl

theorem add_ofNat_eq_iff (f y : UInt32) (n : Nat) :
    f + UInt32.ofNat n = y ↔ n % 4294967296 = (y - f).toNat := by
  rw [← UInt32.toNat_inj, UInt32.toNat_add, UInt32.toNat_sub, UInt32.toNat_ofNat']
  have hy : y.toNat < 4294967296 := y.toNat_lt_size
  have hf : f.toNat < 4294967296 := f.toNat_lt_size
  have h32 : (2 : Nat) ^ 32 = 4294967296 := rfl
  rw [h32]
  omega

theorem or_some_or (o : Option UInt8) (x : UInt8) (z : Option UInt8) :
    (o.or (some x)).or z = o.or (some x) := by
  cases o <;> rfl

theorem valueAt_map (hs : List SentOctet) (g : SentOctet → SentOctet)
    (hseq : ∀ h, (g h).seq = h.seq) (hval : ∀ h, (g h).value = h.value) (y : UInt32) :
    valueAt (hs.map g) y = valueAt hs y := by
  unfold valueAt
  rw [List.find?_map]
  have hp : ((fun h => h.seq == y) ∘ g) = (fun h => h.seq == y) := by
    funext h
    simp [hseq]
  rw [hp]
  cases List.find? (fun h => h.seq == y) hs <;> simp [hval]

theorem valueAt_append_one (hs : List SentOctet) (x : SentOctet) (y : UInt32) :
    valueAt (hs ++ [x]) y = (valueAt hs y).or (if x.seq = y then some x.value else none) := by
  unfold valueAt
  rw [List.find?_append]
  cases List.find? (fun h => h.seq == y) hs with
  | some h => rfl
  | none =>
    by_cases hx : x.seq = y
    · simp [hx]
    · simp [hx]

theorem valueAt_isSome {hs : List SentOctet} {y : UInt32}
    (h : hs.any (fun h => h.seq == y) = true) : ∃ v, valueAt hs y = some v := by
  unfold valueAt
  cases hf : List.find? (fun h => h.seq == y) hs with
  | some o => exact ⟨o.value, rfl⟩
  | none =>
    rw [List.find?_eq_none] at hf
    rw [List.any_eq_true] at h
    obtain ⟨x, hx, hp⟩ := h
    exact absurd hp (hf x hx)

theorem valueAt_innerStep (t : Tx) (inside : Bool) (hs : List SentOctet) (i : Nat) (y : UInt32) :
    valueAt (innerStep t inside hs i) y =
      (valueAt hs y).or (if y = t.seg.firstDataSeq + UInt32.ofNat i
        then some (t.seg.data.getD i 0) else none) := by
  unfold innerStep
  dsimp only
  split
  · rename_i hany
    rw [valueAt_map]
    · by_cases hy : y = t.seg.firstDataSeq + UInt32.ofNat i
      · subst hy
        obtain ⟨v, hv⟩ := valueAt_isSome hany
        rw [hv]
        simp
      · simp [hy]
    · intro h
      split <;> rfl
    · intro h
      split <;> rfl
  · rw [valueAt_append_one]
    by_cases hy : y = t.seg.firstDataSeq + UInt32.ofNat i
    · subst hy
      simp
    · have hy' : ¬ t.seg.firstDataSeq + UInt32.ofNat i = y := fun h => hy h.symm
      simp [hy, hy']

/-- The octets `sentOctets` takes from the first `n` octets of `t`'s data. -/
def prefixValue (t : Tx) (n : Nat) (y : UInt32) : Option UInt8 :=
  if (y - t.seg.firstDataSeq).toNat < n
  then some (t.seg.data.getD (y - t.seg.firstDataSeq).toNat 0) else none

theorem valueAt_inner (t : Tx) (inside : Bool) (y : UInt32) :
    ∀ (n : Nat) (hs : List SentOctet),
      valueAt ((List.range n).foldl (innerStep t inside) hs) y =
        (valueAt hs y).or (prefixValue t n y)
  | 0, hs => by simp [prefixValue]
  | n + 1, hs => by
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [valueAt_innerStep, valueAt_inner t inside y n hs]
    have hlt : (y - t.seg.firstDataSeq).toNat < 4294967296 := (y - t.seg.firstDataSeq).toNat_lt_size
    have key := add_ofNat_eq_iff t.seg.firstDataSeq y n
    by_cases h1 : (y - t.seg.firstDataSeq).toNat < n
    · have hp : prefixValue t n y =
          some (t.seg.data.getD (y - t.seg.firstDataSeq).toNat 0) := by
        simp [prefixValue, h1]
      have hq : prefixValue t (n + 1) y =
          some (t.seg.data.getD (y - t.seg.firstDataSeq).toNat 0) := by
        simp [prefixValue, show (y - t.seg.firstDataSeq).toNat < n + 1 by omega]
      rw [hp, hq, or_some_or]
    · have hp : prefixValue t n y = none := by simp [prefixValue, h1]
      by_cases h2 : (y - t.seg.firstDataSeq).toNat = n
      · have hy : y = t.seg.firstDataSeq + UInt32.ofNat n :=
          (key.2 (by omega)).symm
        have hq : prefixValue t (n + 1) y = some (t.seg.data.getD n 0) := by
          simp [prefixValue, h2]
        rw [hp, hq, ite_eq_left hy]
        cases valueAt hs y <;> rfl
      · have hy : ¬ y = t.seg.firstDataSeq + UInt32.ofNat n := fun hy =>
          h2 (by have := key.1 hy.symm; omega)
        have hq : prefixValue t (n + 1) y = none := by
          simp [prefixValue, show ¬ (y - t.seg.firstDataSeq).toNat < n + 1 by omega]
        rw [hp, hq, ite_eq_right hy]
        cases valueAt hs y <;> rfl

theorem valueAt_outerStep (a : Agreed) (held : List SentOctet) (segs : List Seg)
    (pe : List Event × Event) (hrx : pe.2.rx? = none)
    (inv : ∀ y, valueAt held y = lookupSegs segs y) (y : UInt32) :
    valueAt (outerStep a held pe) y = lookupSegs (segStep a segs pe) y := by
  obtain ⟨pre, e⟩ := pe
  cases e with
  | sent t =>
    simp only [outerStep, segStep]
    by_cases hc : (t.seg.header.flags.rst || keepAliveForm (sndState a pre) t.seg) = true
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact inv y
    · rw [ite_eq_right hc, ite_eq_right hc, valueAt_inner, lookupSegs_append, inv y]
      simp [lookupSegs, segValue, prefixValue]
  | received x => exact absurd hrx (by simp [Event.rx?])
  | cwndReduced _ => exact inv y
  | pathMtuReduced _ _ => exact inv y
  | pathMtuConfirmed _ _ => exact inv y
  | pathProbeRequested _ _ _ => exact inv y
  | closed _ _ => exact inv y

theorem valueAt_fold (a : Agreed) :
    ∀ (L : List (List Event × Event)), (∀ pe ∈ L, pe.2.rx? = none) →
      ∀ (held : List SentOctet) (segs : List Seg), (∀ y, valueAt held y = lookupSegs segs y) →
        ∀ y, valueAt (L.foldl (outerStep a) held) y = lookupSegs (L.foldl (segStep a) segs) y
  | [], _, _, _, inv, y => inv y
  | pe :: L, hL, held, segs, inv, y => by
    simp only [List.foldl_cons]
    exact valueAt_fold a L (fun q hq => hL q (List.mem_cons_of_mem _ hq)) _ _
      (valueAt_outerStep a held segs pe (hL pe (by simp)) inv) y

theorem valueAt_sentOctets (a : Agreed) (p : List Event) (hp : NoRx p) (y : UInt32) :
    valueAt (sentOctets a p) y = lookupSegs (segsOf a p) y := by
  rw [sentOctets_eq]
  exact valueAt_fold a (withPrefix p) (fun pe hpe => hp _ (mem_withPrefix hpe)) [] []
    (fun _ => rfl) y

/-! ## The sequence clauses with the kept values -/

def octetFast (st : SndState) (segs : List Seg) (s : Segment) (i : Nat) : Prop :=
  let seq := s.firstDataSeq + UInt32.ofNat i
  match lookupRev segs seq with
  | some v => s.data.getD i 0 = v
  | none => st.iss = none ∨ inRange32 st.nxt s.data.length seq = true

instance (st : SndState) (segs : List Seg) (s : Segment) (i : Nat) :
    Decidable (octetFast st segs s i) := by
  unfold octetFast
  dsimp only
  split <;> infer_instance

def beforeFinAt (fin : Option UInt32) (y : UInt32) : Prop :=
  match fin with
  | none => True
  | some f => lt32 y f = true

instance (fin : Option UInt32) (y : UInt32) : Decidable (beforeFinAt fin y) := by
  unfold beforeFinAt
  split <;> infer_instance

def finPositionAt (st : SndState) (fin : Option UInt32) (s : Segment) : Prop :=
  match fin with
  | some f => finSeqOf s = f
  | none => le32 st.nxt (finSeqOf s) = true

instance (st : SndState) (fin : Option UInt32) (s : Segment) :
    Decidable (finPositionAt st fin s) := by
  unfold finPositionAt
  split <;> infer_instance

/-- No kept segment covers any octet of `s`: for each, the forward distance
from its start to `s`'s first octet is at least its length, and `s` ends
before that distance wraps. Checked once per segment instead of a lookup per
octet. -/
def NewRange (segs : List Seg) (s : Segment) : Bool :=
  segs.all fun g => decide (g.2.1 ≤ (s.firstDataSeq - g.1).toNat) &&
    decide ((s.firstDataSeq - g.1).toNat + s.data.length ≤ 4294967296)

theorem sub_add_toNat (a f : UInt32) (i : Nat) (h : (a - f).toNat + i < 4294967296) :
    (a + UInt32.ofNat i - f).toNat = (a - f).toNat + i := by
  simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat']
  simp only [UInt32.toNat_sub] at h
  have ha : a.toNat < 4294967296 := a.toNat_lt_size
  have hf : f.toNat < 4294967296 := f.toNat_lt_size
  have h32 : (2 : Nat) ^ 32 = 4294967296 := rfl
  try rw [h32] at h
  try rw [h32]
  omega

theorem lookupRev_new {s : Segment} {i : Nat} (hi : i < s.data.length) :
    ∀ segs : List Seg, NewRange segs s = true →
      lookupRev segs (s.firstDataSeq + UInt32.ofNat i) = none
  | [], _ => rfl
  | g :: rest, h => by
    simp only [NewRange, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hd : (s.firstDataSeq + UInt32.ofNat i - g.1).toNat = (s.firstDataSeq - g.1).toNat + i :=
      sub_add_toNat _ _ _ (by omega)
    show (lookupRev rest _).or (segValue g _) = none
    rw [lookupRev_new hi rest h3]
    unfold segValue
    rw [hd, ite_eq_right (by omega)]
    rfl

theorem octetFast_new {st : SndState} {segs : List Seg} {s : Segment} {i : Nat}
    (h : lookupRev segs (s.firstDataSeq + UInt32.ofNat i) = none) :
    octetFast st segs s i ↔
      (st.iss = none ∨ inRange32 st.nxt s.data.length (s.firstDataSeq + UInt32.ofNat i) = true) := by
  unfold octetFast
  simp only [h]

/-- The octet clauses of `SequenceClauses`, with no lookups for a segment of
new data. -/
def OctetsFast (st : SndState) (segs : List Seg) (fin : Option UInt32) (s : Segment) : Prop :=
  if NewRange segs s then
    ∀ i ∈ List.range s.data.length,
      (st.iss = none ∨ inRange32 st.nxt s.data.length (s.firstDataSeq + UInt32.ofNat i) = true) ∧
      beforeFinAt fin (s.firstDataSeq + UInt32.ofNat i)
  else
    ∀ i ∈ List.range s.data.length,
      octetFast st segs s i ∧ beforeFinAt fin (s.firstDataSeq + UInt32.ofNat i)

instance (st : SndState) (segs : List Seg) (fin : Option UInt32) (s : Segment) :
    Decidable (OctetsFast st segs fin s) := by
  unfold OctetsFast
  split <;> infer_instance

theorem octetsFast_iff (st : SndState) (segs : List Seg) (fin : Option UInt32) (s : Segment) :
    OctetsFast st segs fin s ↔ ∀ i ∈ List.range s.data.length,
      octetFast st segs s i ∧ beforeFinAt fin (s.firstDataSeq + UInt32.ofNat i) := by
  unfold OctetsFast
  split
  · rename_i hnew
    refine forall_congr' fun i => imp_congr_right fun hi => ?_
    rw [octetFast_new (lookupRev_new (List.mem_range.mp hi) segs hnew)]
  · exact Iff.rfl

/-- `SendSequenceOk` (as `SequenceClauses`) with the kept values. -/
def SendFast (st : SndState) (segs : List Seg) (fin : Option UInt32) (s : Segment) : Prop :=
  keepAliveForm st s = false → s.header.flags.rst = false →
    (s.header.flags.syn = true → s.header.flags.fin = false) ∧
    OctetsFast st segs fin s ∧
    (s.header.flags.fin = true → finPositionAt st fin s)

instance (st : SndState) (segs : List Seg) (fin : Option UInt32) (s : Segment) :
    Decidable (SendFast st segs fin s) := by
  unfold SendFast
  infer_instance

/-- `octetConsistent` with the kept segments. -/
def octetConsistentFast (segs : List Seg) (s : Segment) (i : Nat) : Prop :=
  match lookupRev segs (s.firstDataSeq + UInt32.ofNat i) with
  | some v => s.data.getD i 0 = v
  | none => True

instance (segs : List Seg) (s : Segment) (i : Nat) : Decidable (octetConsistentFast segs s i) := by
  unfold octetConsistentFast
  split <;> infer_instance

/-- Whether a kept segment shares a sequence position with `s`. -/
def overlaps (s : Segment) (g : Seg) : Bool := !NewRange [g] s

/-- `s`'s data lies inside the data of the kept segment `g`, without wrapping. -/
def within (s : Segment) (g : Seg) : Prop :=
  (s.firstDataSeq - g.1).toNat + s.data.length ≤ g.2.1 ∧
  (s.firstDataSeq - g.1).toNat + s.data.length ≤ g.2.2.length ∧
  (s.firstDataSeq - g.1).toNat + s.data.length ≤ 4294967296

instance (s : Segment) (g : Seg) : Decidable (within s g) := by
  unfold within
  infer_instance

/-- The octet clauses of `octetConsistentFast` for a segment that repeats
octets sent before. The oldest kept segment it overlaps gives the value of
every octet it covers (`lookupRev`); when that segment holds all of `s`, the
octets are compared as one slice instead of one lookup each. A repeated
segment is most often a retransmission with the boundaries of the first copy. -/
def OldOctetsFast (segs : List Seg) (s : Segment) : Prop :=
  match segs.reverse.find? (overlaps s) with
  | some g =>
    if within s g then
      s.data = (g.2.2.drop (s.firstDataSeq - g.1).toNat).take s.data.length
    else ∀ i ∈ List.range s.data.length, octetConsistentFast segs s i
  | none => ∀ i ∈ List.range s.data.length, octetConsistentFast segs s i

instance (segs : List Seg) (s : Segment) : Decidable (OldOctetsFast segs s) := by
  unfold OldOctetsFast
  split
  · split <;> infer_instance
  · infer_instance

theorem slice_iff (a b : List UInt8) (off : Nat) (h : off + a.length ≤ b.length) :
    a = (b.drop off).take a.length ↔
      ∀ i ∈ List.range a.length, a.getD i 0 = b.getD (off + i) 0 := by
  have key : ∀ i < a.length, ((b.drop off).take a.length)[i]? = b[off + i]? := by
    intro i hi
    rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
  constructor
  · intro e i hi
    rw [List.mem_range] at hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ← key i hi, ← e]
  · intro hall
    apply List.ext_getElem?
    intro i
    by_cases hi : i < a.length
    · have hb : off + i < b.length := by omega
      have := hall i (List.mem_range.mpr hi)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hb, Option.getD_some] at this
      rw [key i hi, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hb, this]
    · have ha : a[i]? = none := List.getElem?_eq_none (by omega)
      have ht : ((b.drop off).take a.length)[i]? = none :=
        List.getElem?_take_eq_none (Nat.le_of_not_lt hi)
      rw [ha, ht]

theorem segValue_within {s : Segment} {g : Seg} {i : Nat} (hi : i < s.data.length)
    (h1 : (s.firstDataSeq - g.1).toNat + s.data.length ≤ g.2.1)
    (h3 : (s.firstDataSeq - g.1).toNat + s.data.length ≤ 4294967296) :
    segValue g (s.firstDataSeq + UInt32.ofNat i) =
      some (g.2.2.getD ((s.firstDataSeq - g.1).toNat + i) 0) := by
  have hd := sub_add_toNat s.firstDataSeq g.1 i (by omega)
  unfold segValue
  rw [hd]
  exact ite_eq_left (by omega)

theorem segValue_apart {s : Segment} {a : Seg} {i : Nat} (hi : i < s.data.length)
    (h : (!overlaps s a) = true) : segValue a (s.firstDataSeq + UInt32.ofNat i) = none := by
  have hn : NewRange [a] s = true := by simpa [overlaps] using h
  have := lookupRev_new hi [a] hn
  simpa [lookupRev] using this

theorem lookupSegs_apart {s : Segment} {i : Nat} (hi : i < s.data.length) :
    ∀ pre : List Seg, (∀ a ∈ pre, (!overlaps s a) = true) →
      lookupSegs pre (s.firstDataSeq + UInt32.ofNat i) = none
  | [], _ => rfl
  | a :: rest, h => by
    show (segValue a _).or (lookupSegs rest _) = none
    rw [segValue_apart hi (h a (by simp)),
      lookupSegs_apart hi rest (fun b hb => h b (by simp [hb]))]
    rfl

theorem oldOctetsFast_iff (segs : List Seg) (s : Segment) :
    OldOctetsFast segs s ↔ ∀ i ∈ List.range s.data.length, octetConsistentFast segs s i := by
  unfold OldOctetsFast
  split
  · rename_i g hg
    split
    · rename_i hw
      obtain ⟨h1, h2, h3⟩ := hw
      obtain ⟨-, pre, bs, heq, hpre⟩ := List.find?_eq_some_iff_append.mp hg
      rw [slice_iff _ _ _ h2]
      refine forall_congr' fun i => imp_congr_right fun hi => ?_
      have hi' := List.mem_range.mp hi
      have hl : lookupRev segs (s.firstDataSeq + UInt32.ofNat i) =
          some (g.2.2.getD ((s.firstDataSeq - g.1).toNat + i) 0) := by
        rw [← List.reverse_reverse segs, lookupRev_reverse, heq, lookupSegs_append,
          lookupSegs_apart hi' pre hpre]
        show (none : Option UInt8).or ((segValue g _).or (lookupSegs bs _)) = _
        rw [segValue_within hi' h1 h3]
        rfl
      unfold octetConsistentFast
      simp only [hl]
    · exact Iff.rfl
  · exact Iff.rfl

/-- The octet clauses of `ConsistentOk`, with no lookups for a segment of new
data and one slice comparison for a segment inside an earlier one. -/
def OctetsConsistentFast (segs : List Seg) (fin : Option UInt32) (s : Segment) : Prop :=
  if NewRange segs s then
    ∀ i ∈ List.range s.data.length, beforeFinAt fin (s.firstDataSeq + UInt32.ofNat i)
  else
    OldOctetsFast segs s ∧
      ∀ i ∈ List.range s.data.length, beforeFinAt fin (s.firstDataSeq + UInt32.ofNat i)

instance (segs : List Seg) (fin : Option UInt32) (s : Segment) :
    Decidable (OctetsConsistentFast segs fin s) := by
  unfold OctetsConsistentFast
  split <;> infer_instance

theorem octetsConsistentFast_iff (segs : List Seg) (fin : Option UInt32) (s : Segment) :
    OctetsConsistentFast segs fin s ↔ ∀ i ∈ List.range s.data.length,
      octetConsistentFast segs s i ∧ beforeFinAt fin (s.firstDataSeq + UInt32.ofNat i) := by
  unfold OctetsConsistentFast
  split
  · rename_i hnew
    refine forall_congr' fun i => imp_congr_right fun hi => ?_
    have hn := lookupRev_new (List.mem_range.mp hi) segs hnew
    unfold octetConsistentFast
    rw [hn]
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  · rw [oldOctetsFast_iff]
    exact ⟨fun ⟨h1, h2⟩ i hi => ⟨h1 i hi, h2 i hi⟩,
      fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩⟩

/-- `ConsistentOk` with the kept values. -/
def ConsistentFast (st : SndState) (segs : List Seg) (fin : Option UInt32) (s : Segment) : Prop :=
  keepAliveForm st s = false → s.header.flags.rst = false →
    (s.header.flags.syn = true → s.header.flags.fin = false) ∧
    OctetsConsistentFast segs fin s ∧
    (s.header.flags.fin = true → finPositionAt st fin s)

instance (st : SndState) (segs : List Seg) (fin : Option UInt32) (s : Segment) :
    Decidable (ConsistentFast st segs fin s) := by
  unfold ConsistentFast
  infer_instance

/-- `SequenceOk` with the kept values. -/
def SeqFast (role : Role) (st : SndState) (segs : List Seg) (fin : Option UInt32) (s : Segment) :
    Prop :=
  (s.header.flags.syn = true → st.iss = none ∨ st.iss = some s.header.seq) ∧
  match role with
  | .host => SendFast st segs fin s ∧
      (s.header.flags.syn = false → s.header.flags.rst = false → le32 s.header.seq st.nxt = true)
  | .peer => ConsistentFast st segs fin s

instance (role : Role) (st : SndState) (segs : List Seg) (fin : Option UInt32) (s : Segment) :
    Decidable (SeqFast role st segs fin s) := by
  cases role <;> dsimp only [SeqFast] <;> infer_instance

theorem octet_iff (a : Agreed) (p : List Event) (hp : NoRx p) (s : Segment) (i : Nat) :
    octetOk a p s i ↔ octetFast (sndState a p) (segsOf a p).reverse s i := by
  unfold octetOk octetFast
  dsimp only
  rw [lookupRev_reverse, ← valueAt_sentOctets a p hp]
  unfold valueAt
  cases List.find? (fun h => h.seq == s.firstDataSeq + UInt32.ofNat i) (sentOctets a p) <;>
    exact Iff.rfl

theorem sendFast_iff (a : Agreed) (p : List Event) (hp : NoRx p) (s : Segment) :
    SendFast (sndState a p) (segsOf a p).reverse (ourFinSeq p) s ↔ SendSequenceOk a p s := by
  rw [← sequenceClauses_iff]
  unfold SendFast SequenceClauses
  simp only [octetsFast_iff, octet_iff a p hp]
  exact Iff.rfl

theorem octetConsistent_iff (a : Agreed) (p : List Event) (hp : NoRx p) (s : Segment) (i : Nat) :
    octetConsistent a p s i ↔ octetConsistentFast (segsOf a p).reverse s i := by
  unfold octetConsistent octetConsistentFast
  rw [lookupRev_reverse, ← valueAt_sentOctets a p hp]
  unfold valueAt
  cases List.find? (fun h => h.seq == s.firstDataSeq + UInt32.ofNat i) (sentOctets a p) <;>
    exact Iff.rfl

theorem consistentFast_iff (a : Agreed) (p : List Event) (hp : NoRx p) (s : Segment) :
    ConsistentFast (sndState a p) (segsOf a p).reverse (ourFinSeq p) s ↔ ConsistentOk a p s := by
  unfold ConsistentFast ConsistentOk
  simp only [octetsConsistentFast_iff, octetConsistent_iff a p hp]
  exact Iff.rfl

theorem seqFast_iff (role : Role) (h : History) (fromClient : Bool) (hp : NoRx (h.side fromClient))
    (s : Segment) :
    SeqFast role (sndState sendProjection (h.side fromClient))
        (segsOf sendProjection (h.side fromClient)).reverse (ourFinSeq (h.side fromClient)) s ↔
      SequenceOk role h fromClient s := by
  cases role
  · unfold SeqFast SequenceOk
    dsimp only
    rw [sendFast_iff _ _ hp]
  · unfold SeqFast SequenceOk
    dsimp only
    rw [consistentFast_iff _ _ hp]

/-! ## One side's kept values -/

structure Side where
  snd : SndState
  /-- Newest first. -/
  segs : List Seg
  fin : Option UInt32

def Side.init : Side := { snd := SndState.init, segs := [], fin := none }

def Side.Tracks (x : Side) (l : List Event) : Prop :=
  NoRx l ∧ x.snd = sndState sendProjection l ∧ x.segs = (segsOf sendProjection l).reverse ∧
    x.fin = ourFinSeq l

theorem Side.init_tracks : Side.init.Tracks [] :=
  ⟨fun _ h => (nomatch h), rfl, rfl, rfl⟩

def Side.record (x : Side) (b : Bytes) (s : Segment) : Side :=
  { snd := sndStep sendProjection x.snd ([], sendEvent b s)
    segs := if s.header.flags.rst || keepAliveForm x.snd s then x.segs
      else (s.firstDataSeq, s.data.length, s.data) :: x.segs
    fin := x.fin.or (if s.header.flags.fin && !s.header.flags.rst then some (finSeqOf s) else none) }

theorem ourFinSeq_append (l : List Event) (b : Bytes) (s : Segment) :
    ourFinSeq (l ++ [sendEvent b s]) = (ourFinSeq l).or
      (if s.header.flags.fin && !s.header.flags.rst then some (finSeqOf s) else none) := by
  unfold ourFinSeq txs
  rw [List.filterMap_append, List.find?_append]
  cases List.find? (fun t => t.seg.header.flags.fin && !t.seg.header.flags.rst)
      (List.filterMap Event.tx? l) with
  | some t => rfl
  | none =>
    by_cases hf : (s.header.flags.fin && !s.header.flags.rst) = true
    · simp [sendEvent, Event.tx?, hf]
    · simp [sendEvent, Event.tx?, hf]

theorem Side.record_tracks {x : Side} {l : List Event} (h : x.Tracks l) (b : Bytes)
    (s : Segment) : (x.record b s).Tracks (l ++ [sendEvent b s]) := by
  obtain ⟨hn, hs, hg, hf⟩ := h
  refine ⟨hn.append_sent b s, ?_, ?_, ?_⟩
  · show sndStep sendProjection x.snd ([], sendEvent b s) = _
    rw [sndState_append, ← hs]
    rfl
  · show (if s.header.flags.rst || keepAliveForm x.snd s then x.segs
      else (s.firstDataSeq, s.data.length, s.data) :: x.segs) = _
    rw [segsOf_append]
    simp only [segStep, sendEvent, ← hs]
    by_cases hC : (s.header.flags.rst || keepAliveForm x.snd s) = true
    · rw [ite_eq_left hC, ite_eq_left hC]
      exact hg
    · rw [ite_eq_right hC, ite_eq_right hC, List.reverse_append, hg]
      rfl
  · rw [ourFinSeq_append, ← hf]
    rfl

/-! ## The run -/

def AckFast (h : History) (peer : SndState) (s : Segment) : Prop :=
  s.header.flags.ack = true →
    peer.iss.isSome = true ∧ le32 s.header.ack peer.nxt = true ∧
      (synOnly h.client = true → synOnly h.server = true → s.header.ack = peer.nxt) ∧
      (s.isSynAck = true → peer.iss.map (· + 1) = some s.header.ack)

instance (h : History) (peer : SndState) (s : Segment) : Decidable (AckFast h peer s) := by
  unfold AckFast
  infer_instance

def SegmentOkFast (c : Capture) (h : History) (own peer : Side) (b : Bytes) (s : Segment) : Prop :=
  let fromClient := s.header.srcPort == c.clientPort
  let role := c.role fromClient
  WireOk role c.net s b ∧ PortsOk c fromClient s ∧ HandshakeOk role h fromClient s ∧
    SeqFast role own.snd own.segs own.fin s ∧ AckFast h peer.snd s ∧ OptionsOk h fromClient s

instance (c : Capture) (h : History) (own peer : Side) (b : Bytes) (s : Segment) :
    Decidable (SegmentOkFast c h own peer b s) := by
  unfold SegmentOkFast
  infer_instance

theorem segmentOkFast_iff (c : Capture) (h : History) (own peer : Side) (b : Bytes) (s : Segment)
    (ho : own.Tracks (h.side (s.header.srcPort == c.clientPort)))
    (hp : peer.Tracks (h.side (!(s.header.srcPort == c.clientPort)))) :
    SegmentOkFast c h own peer b s ↔ SegmentOk c h b s := by
  obtain ⟨hn, hs, hg, hf⟩ := ho
  obtain ⟨-, hps, -, -⟩ := hp
  unfold SegmentOkFast SegmentOk
  dsimp only
  rw [hs, hg, hf, seqFast_iff _ _ _ hn]
  unfold AckFast AckOk
  rw [hps]

/-- `AbortOk` with the kept values. -/
def AbortFast (role : Role) (h : History) (fromClient : Bool) (own peer : Side) (s : Segment) :
    Prop :=
  let f := s.header.flags
  (ourSyns (h.side fromClient)).isEmpty = false ∧
  (ourSyns (h.side (!fromClient))).isEmpty = false ∧
  (match role with
   | .host => own.fin = none ∨ peer.fin = none
   | .peer => own.fin = none) ∧
  s.header.seq = own.snd.nxt ∧ f.ack = false ∧ f.syn = false ∧
  f.fin = false ∧ f.urg = false ∧ f.psh = false

instance (role : Role) (h : History) (b : Bool) (own peer : Side) (s : Segment) :
    Decidable (AbortFast role h b own peer s) := by
  cases role <;> dsimp only [AbortFast] <;> infer_instance

def ResetOkFast (c : Capture) (h : History) (own peer : Side) (b : Bytes) (s : Segment) : Prop :=
  let fromClient := s.header.srcPort == c.clientPort
  let role := c.role fromClient
  WireOk role c.net s b ∧ PortsOk c fromClient s ∧ AckFast h peer.snd s ∧
    OptionsOk h fromClient s ∧
    (AbortFast role h fromClient own peer s ∨ (role = .peer ∧ ReplyResetOk h fromClient s))

instance (c : Capture) (h : History) (own peer : Side) (b : Bytes) (s : Segment) :
    Decidable (ResetOkFast c h own peer b s) := by
  unfold ResetOkFast
  infer_instance

theorem resetOkFast_iff (c : Capture) (h : History) (own peer : Side) (b : Bytes) (s : Segment)
    (ho : own.Tracks (h.side (s.header.srcPort == c.clientPort)))
    (hp : peer.Tracks (h.side (!(s.header.srcPort == c.clientPort)))) :
    ResetOkFast c h own peer b s ↔ ResetOk c h b s := by
  obtain ⟨-, hs, -, hf⟩ := ho
  obtain ⟨-, hps, -, hpf⟩ := hp
  unfold ResetOkFast ResetOk AbortFast AbortOk AckFast AckOk
  dsimp only
  rw [hs, hf, hps, hpf]
  exact Iff.rfl

/-- The sides of a history, told apart by the client port. -/
def sidesFor (fromClient : Bool) (xc xs : Side) : Side × Side :=
  if fromClient then (xc, xs) else (xs, xc)

/-- `checkTrail` with the sides as the run left them. -/
def checkTrailFast (c : Capture) (h : History) (xc xs : Side) : List Packet → Bool
  | [] => true
  | p :: rest =>
    let b := p.segmentBytes c.net
    match decodeFinite c.net b with
    | .error _ => false
    | .ok s =>
      let fromClient := s.header.srcPort == c.clientPort
      let (own, peer) := sidesFor fromClient xc xs
      decide (c.role fromClient = .peer) && s.header.flags.rst &&
        decide (ResetOkFast c h own peer b s) && checkTrailFast c h xc xs rest

theorem checkTrailFast_eq (c : Capture) (h : History) (xc xs : Side) (hc : xc.Tracks h.client)
    (hs : xs.Tracks h.server) :
    ∀ ps : List Packet, checkTrailFast c h xc xs ps = checkTrail c h ps
  | [] => rfl
  | p :: rest => by
    simp only [checkTrailFast, checkTrail]
    cases decodeFinite c.net (p.segmentBytes c.net) with
    | error e => rfl
    | ok s =>
      dsimp only
      cases hfc : (s.header.srcPort == c.clientPort)
      · have own : xs.Tracks (h.side false) := hs
        have peer : xc.Tracks (h.side true) := hc
        simp only [sidesFor, Bool.false_eq_true, ↓reduceIte]
        rw [decide_eq_decide.mpr (resetOkFast_iff c h xs xc _ s (by rw [hfc]; exact own)
          (by rw [hfc]; exact peer)), checkTrailFast_eq c h xc xs hc hs rest]
      · have own : xc.Tracks (h.side true) := hc
        have peer : xs.Tracks (h.side false) := hs
        simp only [sidesFor, ↓reduceIte]
        rw [decide_eq_decide.mpr (resetOkFast_iff c h xc xs _ s (by rw [hfc]; exact own)
          (by rw [hfc]; exact peer)), checkTrailFast_eq c h xc xs hc hs rest]

def checkRunFast (c : Capture) : History → Side → Side → List Packet → Bool
  | h, _, _, [] => decide (Finished h)
  | h, xc, xs, p :: rest =>
    let b := p.segmentBytes c.net
    match decodeFinite c.net b with
    | .error _ => false
    | .ok s =>
      let fromClient := s.header.srcPort == c.clientPort
      let (own, peer) := sidesFor fromClient xc xs
      if s.header.flags.rst then
        decide (ResetOkFast c h own peer b s) && checkTrailFast c h xc xs rest
      else
        decide (SegmentOkFast c h own peer b s) &&
          checkRunFast c (h.record fromClient b s)
            (if fromClient then xc.record b s else xc)
            (if fromClient then xs else xs.record b s) rest

theorem checkRunFast_eq (c : Capture) :
    ∀ (ps : List Packet) (h : History) (xc xs : Side), xc.Tracks h.client → xs.Tracks h.server →
      checkRunFast c h xc xs ps = checkRun c h ps
  | [], h, xc, xs, _, _ => rfl
  | p :: rest, h, xc, xs, hc, hs => by
    simp only [checkRunFast, checkRun]
    cases decodeFinite c.net (p.segmentBytes c.net) with
    | error e => rfl
    | ok s =>
      dsimp only
      cases hfc : (s.header.srcPort == c.clientPort)
      · have own : xs.Tracks (h.side false) := hs
        have peer : xc.Tracks (h.side true) := hc
        simp only [sidesFor, Bool.false_eq_true, ↓reduceIte]
        by_cases hr : s.header.flags.rst = true
        · simp only [hr, ↓reduceIte]
          rw [decide_eq_decide.mpr (resetOkFast_iff c h xs xc _ s (by rw [hfc]; exact own)
            (by rw [hfc]; exact peer)), checkTrailFast_eq c h xc xs hc hs rest]
        · simp only [hr, Bool.false_eq_true, ↓reduceIte]
          rw [decide_eq_decide.mpr (segmentOkFast_iff c h xs xc _ s (by rw [hfc]; exact own)
            (by rw [hfc]; exact peer))]
          congr 1
          exact checkRunFast_eq c rest _ xc _ hc (Side.record_tracks hs _ s)
      · have own : xc.Tracks (h.side true) := hc
        have peer : xs.Tracks (h.side false) := hs
        simp only [sidesFor, ↓reduceIte]
        by_cases hr : s.header.flags.rst = true
        · simp only [hr, ↓reduceIte]
          rw [decide_eq_decide.mpr (resetOkFast_iff c h xc xs _ s (by rw [hfc]; exact own)
            (by rw [hfc]; exact peer)), checkTrailFast_eq c h xc xs hc hs rest]
        · simp only [hr, Bool.false_eq_true, ↓reduceIte]
          rw [decide_eq_decide.mpr (segmentOkFast_iff c h xc xs _ s (by rw [hfc]; exact own)
            (by rw [hfc]; exact peer))]
          congr 1
          exact checkRunFast_eq c rest _ _ xs (Side.record_tracks hc _ s) hs

/-- `Conforms` decided by the kept-values run. -/
instance (priority := high) fastConforms (c : Capture) : Decidable (Conforms c) :=
  decidable_of_iff (checkRunFast c {} Side.init Side.init c.packets = true) (by
    rw [checkRunFast_eq c c.packets {} Side.init Side.init Side.init_tracks Side.init_tracks]
    exact checkRun_iff c {} c.packets)

end TcpTrace
