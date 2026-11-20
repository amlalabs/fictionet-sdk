import ModbusEngineSpec.Satisfiable
import ModbusReplyRoundTrip

/-! # Every queued output has bytes

The engine hands TCP management only ADUs that the protocol can encode
[APP 4.1; TCP 3.1.3, 4.4.1.2, 4.4.2.5]. In every reachable state each queued
output has an `OutboundBytes` witness (`reach_outputs_encodable`), so an
engine meeting `EngineObligations` writes bytes for every output it drains
(`drained_encodable`, through `encodeComplete`).

The facts carried from step to step (`WireInv`):

* a client transaction's request is in the codec's domain, so
  `encodeRequest` writes it (`Modbus.RoundTrip.decodeRequest_encode`);
* a stream's next object id is one byte (`PageOk`);
* an executing server transaction's request is in the codec's domain and
  supported; a ready reply is an exception with a response function code
  128-255, or a normal reply with the facts `Modbus.RoundTrip.WireReply`
  of some valid request, so its canonical bytes answer every request it can
  answer (`Modbus.RoundTrip.canonical_answers`);
* the application data model is well formed.

A successful service has these facts from `Executes` (`executes_wire`):
public replies from the request's limits and the data model, extension
replies from the PDU bound `Executes` now states for them. The review's
witness, function 65 with 252 and 253 reply bytes, is
`Modbus.RoundTrip.other_252` and `Modbus.RoundTrip.other_253`. -/

namespace Spec.Outbound

open Spec Spec.Interface Modbus.RoundTrip
open scoped Modbus

/-- A reply TCP management can be handed [APP 4.1, 7; TCP 4.4.2.5]. -/
def ReplyWire : Response → Prop
  | .normal r => ∃ q : Request, q.Valid ∧ WireReply q r
  | .exception fc _ => 0x80 ≤ fc ∧ fc < 0x100

/-- A server transaction's phase, with the facts its reply will need. -/
def SlotWire (c : Config) : SlotPhase → Prop
  | .executing q => q.Valid ∧ Supported c.caps q
  | .ready r => ReplyWire r

/-- A queued output whose PDU has bytes. -/
def OutWire : TcpOutput → Prop
  | .request _ _ _ _ env => env.pdu.Valid
  | .response _ _ env => ReplyWire env.pdu

/-- The facts every reachable state keeps. -/
structure WireInv (c : Config) (s : State) : Prop where
  data : s.data.WellFormed c.caps.supportsIdentification
  pending : ∀ p ∈ s.pending, p.req.Valid
  streams : ∀ st ∈ s.streams, st.nextObject < 256
  slots : ∀ x ∈ s.slots, SlotWire c x.phase
  tcp : ∀ out ∈ s.tcp, OutWire out

/-! ## Bytes for each output -/

theorem functionCode_lt {q : Request} (hq : q.Valid) : q.functionCode < 128 :=
  Modbus.RoundTrip.functionCode_lt q hq

theorem adu_wellFormed (out : TcpOutput) (b : Bytes) (h1 : 1 ≤ b.length)
    (h2 : b.length ≤ Modbus.maxPduLength) : (out.adu b).WellFormed := by
  cases out <;> exact ⟨Fin.isLt _, Fin.isLt _, h1, h2⟩

/-- A queued output with these facts has bytes. -/
theorem outWire_bytes {out : TcpOutput} (h : OutWire out) : ∃ w, OutboundBytes out w := by
  cases out with
  | request key attempt conn remote env =>
    have hq : env.pdu.Valid := h
    let b := Modbus.encodeRequest env.pdu.toWire
    have he : Modbus.EncodesRequest env.pdu.toWire b := encodes_request _ hq
    have hl := Modbus.Interface.decodeRequest_length he
    refine ⟨Modbus.encodeAdu (TcpOutput.adu (.request key attempt conn remote env) b), b,
      ⟨he, fun _ => encodeRequest_padding _ hq⟩, adu_wellFormed _ b hl.1 hl.2, rfl⟩
  | response slot conn env =>
    have hr : ReplyWire env.pdu := h
    cases hp : env.pdu with
    | normal r =>
      rw [hp] at hr
      obtain ⟨q, hq, hw⟩ := hr
      let b := encodeNormal r.toWire
      have hc := canonical_answers q hq r hw
      have hl := Modbus.Interface.decodeResponse_length (encodes_normal q hq r hw)
      refine ⟨Modbus.encodeAdu (TcpOutput.adu (.response slot conn env) b), b, ?_,
        adu_wellFormed _ b hl.1 hl.2, rfl⟩
      simp only [OutboundPdu, hp]
      exact hc
    | exception fc code =>
      rw [hp] at hr
      obtain ⟨h1, h2⟩ := hr
      let b := Modbus.Interface.exceptionPdu fc code
      refine ⟨Modbus.encodeAdu (TcpOutput.adu (.response slot conn env) b), b, ?_,
        adu_wellFormed _ b (by simp [b, Modbus.Interface.exceptionPdu])
          (by simp [b, Modbus.Interface.exceptionPdu, Modbus.maxPduLength]), rfl⟩
      simp only [OutboundPdu, hp]
      exact ⟨h1, h2, rfl⟩


theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {vs : List β}, List.Forall₂ R l vs → ∀ b ∈ vs, ∃ a ∈ l, R a b
  | _, _, .nil => by simp
  | _, _, .cons h hs => by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a, ha, hr⟩ := forall₂_mem_right hs b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-! ## A successful service's reply has the facts -/

theorem mapM_forall₂ {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (vs : List β), l.mapM f = some vs → List.Forall₂ (fun a b => f a = some b) l vs
  | [], vs, h => by simp at h; subst h; exact .nil
  | a :: l, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact .cons hb (mapM_forall₂ f l bs hbs)

theorem readRange_spec {α : Type} {t : Nat → Option α} {a n : Nat} {vs : List α}
    (h : readRange t a n = some vs) : vs.length = n ∧ ∀ v ∈ vs, ∃ i, t i = some v := by
  have hf := mapM_forall₂ _ _ _ h
  refine ⟨by rw [← hf.length_eq, List.length_range], fun v hv => ?_⟩
  obtain ⟨i, -, hi⟩ := forall₂_mem_right hf v hv
  exact ⟨a + i, hi⟩

theorem regs_lt {t : Nat → Option Nat} {a n : Nat} {vs : List Nat}
    (h : readRange t a n = some vs) (ht : ∀ i v, t i = some v → v < 65536) :
    vs.length = n ∧ ∀ v ∈ vs, v < 65536 := by
  obtain ⟨hl, hv⟩ := readRange_spec h
  exact ⟨hl, fun v hv' => by obtain ⟨i, hi⟩ := hv v hv'; exact ht i v hi⟩

/-! ### Device identification [APP 6.21] -/

/-- The objects a stream access selects, before its starting object. -/
def selected (m : DataModel) (code : ReadDevIdCode) : List (Nat × Bytes) :=
  m.objectOrder.filterMap fun i =>
    if objectCategory i ≤ min code.level m.level then (m.deviceObjects i).map (i, ·) else none

theorem streamObjects_eq (m : DataModel) (code : ReadDevIdCode) (oid : Nat) :
    streamObjects m code oid =
      if (selected m code).any (fun o => o.1 == oid) then
        (selected m code).dropWhile (fun o => o.1 != oid) else selected m code := rfl

theorem mem_selected {m : DataModel} {code : ReadDevIdCode} {o : Nat × Bytes}
    (h : o ∈ selected m code) :
    m.deviceObjects o.1 = some o.2 ∧ objectCategory o.1 ≤ min code.level m.level := by
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp h
  split at hi
  · next hc =>
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hi
    exact ⟨hv, hc⟩
  · cases hi

theorem selected_sublist (m : DataModel) (code : ReadDevIdCode) :
    ((selected m code).map Prod.fst).Sublist m.objectOrder := by
  unfold selected
  induction m.objectOrder with
  | nil => simp
  | cons i rest ih =>
    rw [List.filterMap_cons]
    split
    · exact ih.cons _
    · next o ho =>
      have : o.1 = i := by
        split at ho
        · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp ho; rfl
        · cases ho
      simp only [List.map_cons, this]
      exact ih.cons_cons _

theorem mem_stream {m : DataModel} {code : ReadDevIdCode} {oid : Nat} {o : Nat × Bytes}
    (h : o ∈ streamObjects m code oid) : o ∈ selected m code := by
  rw [streamObjects_eq] at h
  split at h
  · exact (List.dropWhile_sublist _).subset h
  · exact h

theorem stream_sublist (m : DataModel) (code : ReadDevIdCode) (oid : Nat) :
    ((streamObjects m code oid).map Prod.fst).Sublist m.objectOrder := by
  refine List.Sublist.trans ?_ (selected_sublist m code)
  rw [streamObjects_eq]
  split
  · exact (List.dropWhile_sublist _).map _
  · exact List.Sublist.refl _

theorem head_dropWhile (oid : Nat) : ∀ l : List (Nat × Bytes),
    l.any (fun o => o.1 == oid) = true →
    (l.dropWhile (fun o => o.1 != oid)).head?.map Prod.fst = some oid
  | [], h => by simp at h
  | o :: l, h => by
    by_cases ho : o.1 = oid
    · simp [ho]
    · have hl : l.any (fun o => o.1 == oid) = true := by simpa [ho] using h
      simp only [List.dropWhile_cons, bne_iff_ne, ne_eq, ho, not_false_eq_true,
        ↓reduceIte]
      exact head_dropWhile oid l hl

theorem notMem_take {l : List Nat} (hn : l.Nodup) {k : Nat} (hk : k < l.length) :
    l[k] ∉ l.take k := by
  intro hm
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hm
  rw [List.length_take] at hj
  rw [List.getElem_take] at he
  have := (List.Nodup.getElem_inj_iff hn).mp he
  omega

/-- The identification invariants of a well-formed model [APP 6.21]. -/
theorem ident {m : DataModel} (hm : m.WellFormed true) :
    1 ≤ m.level ∧ m.level ≤ 3 ∧ m.objectOrder.Nodup ∧ m.objectOrder.head? = some 0 ∧
    (∀ i, i ≤ 2 → (m.deviceObjects i).isSome) ∧
    (∀ i, i ∈ m.objectOrder ↔ (m.deviceObjects i).isSome) ∧
    ∀ i v, m.deviceObjects i = some v →
      i < 256 ∧ (i ≤ 6 ∨ 128 ≤ i) ∧ objectCategory i ≤ m.level ∧
      9 + v.length ≤ 253 ∧ (i ≤ 6 → ∀ b ∈ v, b.val < 128) :=
  hm.2.2.2.2.2.2 rfl

theorem object_facts {m : DataModel} (hm : m.WellFormed true) {i : Nat} {v : Bytes}
    (h : m.deviceObjects i = some v) :
    i < 256 ∧ Modbus.reservedObjectId i = false ∧ Modbus.objectValueOk (i, v) = true ∧
      2 + v.length ≤ 246 := by
  obtain ⟨-, -, -, -, -, -, hobj⟩ := ident hm
  obtain ⟨h1, h2, -, h4, h5⟩ := hobj i v h
  refine ⟨h1, ?_, ?_, by omega⟩
  · simp only [Modbus.reservedObjectId, decide_eq_false_iff_not, not_and, not_le]
    omega
  · simp only [Modbus.objectValueOk]
    split
    · next hi => exact List.all_eq_true.mpr fun b hb => decide_eq_true (h5 hi b hb)
    · rfl

theorem basic_selected {m : DataModel} (hm : m.WellFormed true) {code : ReadDevIdCode}
    (hcode : code ≠ .specific) {i : Nat} (hi : i ≤ 2) : i ∈ (selected m code).map Prod.fst := by
  obtain ⟨hl1, -, -, -, hbasic, hiff, -⟩ := ident hm
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hbasic i hi)
  have hcat : objectCategory i ≤ min code.level m.level := by
    have : objectCategory i = 1 := by simp [objectCategory, Modbus.objCategory]; omega
    rw [this]
    cases code <;> simp_all [Modbus.ReadDevIdCode.level]
  refine List.mem_map.mpr ⟨(i, v), List.mem_filterMap.mpr ⟨i, (hiff i).mpr (by simp [hv]), ?_⟩, rfl⟩
  simp [hcat, hv]

theorem selected_head {m : DataModel} (hm : m.WellFormed true) {code : ReadDevIdCode}
    (hcode : code ≠ .specific) : (selected m code).head?.map Prod.fst = some 0 := by
  obtain ⟨hl1, -, -, hhead, hbasic, -, -⟩ := ident hm
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hbasic 0 (by omega))
  have hcat : objectCategory 0 ≤ min code.level m.level := by
    have : objectCategory 0 = 1 := by simp [objectCategory, Modbus.objCategory]
    rw [this]
    cases code <;> simp_all [Modbus.ReadDevIdCode.level]
  obtain ⟨rest, hrest⟩ : ∃ rest, m.objectOrder = 0 :: rest := by
    cases h : m.objectOrder with
    | nil => rw [h] at hhead; cases hhead
    | cons a rest => rw [h] at hhead; simp at hhead; exact ⟨rest, by rw [hhead]⟩
  unfold selected
  rw [hrest, List.filterMap_cons]
  simp [hcat, hv]

theorem stream_full {m : DataModel} (hm : m.WellFormed true) {code : ReadDevIdCode}
    (hcode : code ≠ .specific) {oid : Nat}
    (h0 : (streamObjects m code oid).head?.map Prod.fst = some 0) :
    streamObjects m code oid = selected m code := by
  rw [streamObjects_eq] at h0 ⊢
  split
  · next hany =>
    simp only [hany, ↓reduceIte, head_dropWhile oid _ hany, Option.some.injEq] at h0
    subst h0
    have hs := selected_head hm hcode
    cases hsel : selected m code with
    | nil => rw [hsel] at hs; cases hs
    | cons o rest =>
      rw [hsel] at hs
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hs
      simp [hs]
  · rfl

/-- The decoder's checks hold for every reply `DevIdExecutes` allows
[APP 6.21]. -/
theorem devId_wire {m : DataModel} (hm : m.WellFormed true) {code : ReadDevIdCode} {oid : Nat}
    {dr : DevIdResponse} (hex : DevIdExecutes m code oid dr)
    (hval : ValueOk m (.readDeviceIdentification code oid)) :
    DevIdWire code oid dr := by
  obtain ⟨hl1, hl3, hnodup, -, -, -, -⟩ := ident hm
  have hconf : ∀ ind : Bool, Modbus.conformityOk (m.level + if ind then 128 else 0) = true := by
    intro ind
    cases ind <;> simp [Modbus.conformityOk] <;> omega
  have hmod : ∀ ind : Bool, (m.level + if ind then 128 else 0) % 0x80 = m.level := by
    intro ind; cases ind <;> simp <;> omega
  unfold DevIdExecutes at hex
  dsimp only at hex
  by_cases hspec : code = .specific
  · simp only [hspec, ↓reduceIte] at hex
    subst hspec
    obtain ⟨v, hv, rfl⟩ := hex
    have hind : m.individual = true := hval
    obtain ⟨hi, hres, hasc, hlen⟩ := object_facts hm hv
    obtain ⟨-, -, -, -, -, -, hobj⟩ := ident hm
    have hcat := (hobj oid v hv).2.2.1
    refine ⟨rfl, hconf _, by simp, fun _ => rfl, by simpa using hi, ?_, by simpa using hres,
      fun _ => ⟨rfl, rfl, by simp [hind]⟩, ?_, fun h => absurd rfl h, by simpa using hasc⟩
    · simp [Modbus.devIdResponseSize, Modbus.maxPduLength]; omega
    · simp only [List.mem_singleton, forall_eq, hmod, true_or, and_true]
      exact hcat
  · simp only [hspec, ↓reduceIte] at hex
    obtain ⟨k, hk1, hk2, hsize, hall, rfl⟩ := hex
    set all := streamObjects m code oid with hall_def
    have hmem : ∀ o ∈ all, m.deviceObjects o.1 = some o.2 ∧
        objectCategory o.1 ≤ min code.level m.level := fun o ho => mem_selected (mem_stream ho)
    have hmemk : ∀ o ∈ all.take k, m.deviceObjects o.1 = some o.2 ∧
        objectCategory o.1 ≤ min code.level m.level :=
      fun o ho => hmem o (List.mem_of_mem_take ho)
    have hnd : (all.map Prod.fst).Nodup := hnodup.sublist (stream_sublist m code oid)
    have hlast : decide (k < all.length) = false → k = all.length := by
      intro h; simp at h; omega
    refine ⟨rfl, hconf _, ?_, ?_, ?_, hsize, ?_, fun h => absurd h hspec, ?_, ?_, ?_⟩
    · -- the next object id is one byte
      dsimp only
      split
      · next hk =>
        have hget : all[k]? = some all[k] := List.getElem?_eq_getElem hk
        rw [hget]
        exact (object_facts hm (hmem _ (List.getElem_mem hk)).1).1
      · omega
    · intro h
      dsimp only at h ⊢
      split
      · next hk => simp [hk] at h
      · rfl
    · intro o ho
      exact (object_facts hm (hmemk o ho).1).1
    · intro o ho
      exact (object_facts hm (hmemk o ho).1).2.1
    · intro o ho
      dsimp only
      rw [hmod]
      exact ⟨le_trans (hmemk o ho).2 (Nat.min_le_right _ _),
        Or.inr (le_trans (hmemk o ho).2 (Nat.min_le_left _ _))⟩
    · intro _
      dsimp only
      have hne : all.take k ≠ [] := by
        intro h
        rw [List.take_eq_nil_iff] at h
        rcases h with h | h
        · omega
        · rw [h] at hk2; simp at hk2; omega
      have hhead : (all.take k).head?.map Prod.fst = all.head?.map Prod.fst := by
        cases hk : k with
        | zero => omega
        | succ k' => cases all <;> simp
      have hndk : ((all.take k).map Prod.fst).Nodup := by
        rw [List.map_take]; exact hnd.sublist (List.take_sublist _ _)
      refine ⟨hne, hndk, ?_, ?_, ?_⟩
      · rw [hhead, hall_def, streamObjects_eq]
        split
        · next hany => exact Or.inl (head_dropWhile oid _ hany)
        · next hany =>
          refine Or.inr ⟨?_, selected_head hm hspec⟩
          have hnot : ∀ i, i ≤ 2 → i ≠ oid := by
            intro i hi he
            subst he
            apply hany
            obtain ⟨o, ho, hoi⟩ := List.mem_map.mp (basic_selected hm hspec hi)
            exact List.any_eq_true.mpr ⟨o, ho, by simp [hoi]⟩
          have := hnot 0 (by omega); have := hnot 1 (by omega); have := hnot 2 (by omega)
          omega
      · rintro ⟨hm0, h0⟩ i hi
        have hk : k = all.length := hlast hm0
        rw [hk, List.take_length] at h0 ⊢
        have hfull : all = selected m code := by
          rw [hall_def]
          exact stream_full hm hspec (by rw [← hall_def]; exact h0)
        rw [hfull]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> exact basic_selected hm hspec (by omega)
      · intro hmore
        simp only [decide_eq_true_eq] at hmore
        have hget : all[k]? = some all[k] := List.getElem?_eq_getElem hmore
        simp only [hmore, ↓reduceIte, hget, Option.map_some, Option.getD_some]
        have hmk := hmem _ (List.getElem_mem hmore)
        refine ⟨?_, (object_facts hm hmk.1).2.1, ?_⟩
        · rw [List.map_take]
          have := notMem_take hnd (k := k) (by simpa using hmore)
          simpa using this
        · rw [hmod]; exact hmk.2
    · intro o ho
      exact (object_facts hm (hmemk o ho).1).2.2.1

/-- A successful service's normal reply has the facts its bytes need
[APP 4.1, 6]: public replies from the request's limits and the data
models, extension replies from the PDU bound `Executes` states. -/
theorem executes_wire {c : Config} {m m' : DataModel} {q : Request} {r : NormalResponse}
    (hs : Supported c.caps q) (hm : m.WellFormed c.caps.supportsIdentification)
    (hm' : m'.WellFormed c.caps.supportsIdentification) (hv : ValueOk m q)
    (he : Executes c.caps m q m' r) : WireReply q r := by
  obtain ⟨-, he⟩ := he
  have hin : ∀ i v, m.inputRegisters i = some v → v < 65536 := fun i v h => (hm.1 i v h).2
  have hhold : ∀ i v, m.holdingRegisters i = some v → v < 65536 := fun i v h => (hm.2.1 i v h).2
  have hhold' : ∀ i v, m'.holdingRegisters i = some v → v < 65536 :=
    fun i v h => (hm'.2.1 i v h).2
  cases q with
  | readCoils a n =>
    obtain ⟨vs, hr, rfl⟩ := he
    exact (readRange_spec hr).1
  | readDiscreteInputs a n =>
    obtain ⟨vs, hr, rfl⟩ := he
    exact (readRange_spec hr).1
  | readHoldingRegisters a n =>
    obtain ⟨vs, hr, rfl⟩ := he
    exact regs_lt hr hhold
  | readInputRegisters a n =>
    obtain ⟨vs, hr, rfl⟩ := he
    exact regs_lt hr hin
  | writeSingleCoil a b =>
    obtain ⟨-, rfl⟩ := he
    exact ⟨rfl, rfl⟩
  | writeSingleRegister a v =>
    obtain ⟨-, rfl⟩ := he
    exact ⟨rfl, rfl⟩
  | writeMultipleCoils a vs =>
    obtain ⟨-, rfl⟩ := he
    exact ⟨rfl, rfl⟩
  | writeMultipleRegisters a vs =>
    obtain ⟨-, rfl⟩ := he
    exact ⟨rfl, rfl⟩
  | maskWriteRegister a n o =>
    obtain ⟨-, rfl⟩ := he
    exact ⟨rfl, rfl, rfl⟩
  | readWriteMultipleRegisters a n w vs =>
    obtain ⟨-, out, hr, rfl⟩ := he
    exact regs_lt hr hhold'
  | readFileRecord subs =>
    obtain ⟨groups, hg, rfl⟩ := he
    have hf := mapM_forall₂ _ _ _ hg
    show List.Forall₂ _ subs groups
    refine hf.imp fun sb g h => ?_
    obtain ⟨hl, hvals⟩ := readRange_spec h
    refine ⟨hl, fun v hv => ?_⟩
    obtain ⟨i, hi⟩ := hvals v hv
    exact (hm.2.2.2.2.1 _ _ _ hi).2.2.2
  | writeFileRecord subs =>
    obtain ⟨-, rfl⟩ := he
    rfl
  | readFifoQueue a =>
    obtain ⟨vs, hq, rfl⟩ := he
    exact ⟨hv vs hq, (hm.2.2.2.2.2.1 a vs hq).2⟩
  | readDeviceIdentification code oid =>
    obtain ⟨dr, hdr, rfl⟩ := he
    have hid : c.caps.supportsIdentification = true := hs.2
    rw [hid] at hm
    exact devId_wire hm hdr hv
  | canopenGeneralReference x =>
    obtain ⟨-, d, rfl, hd⟩ := he
    exact hd
  | other fc x =>
    obtain ⟨-, d, rfl, hd⟩ := he
    exact ⟨rfl, hd⟩

/-! ## Every transition keeps the facts -/

variable {c : Config}

theorem valid_devId (code : ReadDevIdCode) {o : Nat} (h : o < 256) :
    (Request.readDeviceIdentification code o).Valid := ⟨h, trivial⟩

theorem exception_wire {fc : Nat} (h : fc < 128) (code : Byte) :
    ReplyWire (.exception (fc + 128) code) := ⟨by omega, by omega⟩

theorem wire_retire {s : State} (h : WireInv c s) (p : Pending) : WireInv c (retire s p) :=
  ⟨h.data, fun x hx => h.pending x (List.mem_filter.mp hx).1, h.streams, h.slots,
    fun x hx => h.tcp x (List.mem_filter.mp hx).1⟩

theorem wire_fail {s : State} (h : WireInv c s) (p : Pending) (why : Failure) :
    WireInv c (failPending s p why) :=
  have hr := wire_retire h p
  ⟨hr.data, hr.pending, fun x hx => hr.streams x (List.mem_filter.mp hx).1, hr.slots, hr.tcp⟩

theorem wire_close {s : State} (h : WireInv c s) (conn : Nat) : WireInv c (close s conn) :=
  ⟨h.data, fun x hx => h.pending x (List.mem_filter.mp hx).1,
    fun x hx => h.streams x (List.mem_filter.mp hx).1,
    fun x hx => h.slots x (List.mem_filter.mp hx).1,
    fun x hx => h.tcp x (List.mem_filter.mp hx).1⟩

theorem wire_submit {s : State} (h : WireInv c s) (d conn : Nat) (tid : Fin 65536) (unit : Byte)
    (target : UnitTarget) {q : Request} (hq : q.Valid) (stream : Option Nat) :
    WireInv c (submit c s d conn tid unit target q stream) := by
  refine ⟨h.data, ?_, h.streams, h.slots, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.pending x hx
    · rw [List.mem_singleton.mp hx]; exact hq
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.tcp x hx
    · rw [List.mem_singleton.mp hx]; exact hq

theorem wire_refuse {s : State} (h : WireInv c s) (conn : Nat) (tid : Fin 65536) (unit : Byte)
    {fc : Nat} (hfc : fc < 128) (code : Byte) : WireInv c (refuse s conn tid unit fc code) := by
  refine ⟨h.data, h.pending, h.streams, ?_, h.tcp⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h.slots x hx
  · rw [List.mem_singleton.mp hx]; exact exception_wire hfc code

theorem wire_busy {s : State} (h : WireInv c s) (conn : Nat) (tid : Fin 65536) (unit : Byte)
    {fc : Nat} (hfc : fc < 128) :
    WireInv c { s with tcp := s.tcp ++ [responseOutput none conn tid unit
      (.exception (fc + 128) 6)] } := by
  refine ⟨h.data, h.pending, h.streams, h.slots, ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h.tcp x hx
  · rw [List.mem_singleton.mp hx]; exact exception_wire hfc 6

theorem wire_finish {s : State} (h : WireInv c s) (slot : Slot) {m : DataModel}
    (hm : m.WellFormed c.caps.supportsIdentification) {r : Response} (hr : ReplyWire r) :
    WireInv c (finish s slot m r) := by
  refine ⟨hm, h.pending, h.streams, ?_, h.tcp⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  split
  · exact hr
  · exact h.slots y hy

theorem waiting_wire {s : State} (h : WireInv c s) {slot : Slot} {q : Request}
    (hw : Waiting s slot q) : q.Valid ∧ Supported c.caps q := by
  have := h.slots slot hw.1
  rw [hw.2.1] at this
  exact this

theorem wire_phases {s : State} (h : WireInv c s) (f : Pending → Pending)
    (hf : ∀ x, (f x).req = x.req) : WireInv c { s with pending := s.pending.map f } := by
  refine ⟨h.data, ?_, h.streams, h.slots, h.tcp⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rw [hf]; exact h.pending y hy

theorem wire_expireOne (now : Nat) {s : State} (h : WireInv c s) (p : Pending) :
    WireInv c (expireOne now s p) := by
  unfold expireOne
  split
  · split
    · split
      · exact wire_fail h p _
      · exact wire_phases h _ (fun x => by split <;> rfl)
    · exact h
  · exact h

theorem wire_tick {s : State} (h : WireInv c s) (delta : Nat) : WireInv c (tick s delta) := by
  unfold tick
  have start : WireInv c { s with now := s.now + delta } :=
    ⟨h.data, h.pending, h.streams, h.slots, h.tcp⟩
  generalize { s with now := s.now + delta } = u at start
  induction s.pending generalizing u with
  | nil => exact start
  | cons p rest ih => exact ih _ (wire_expireOne _ start p)

theorem wire_drain {s : State} (h : WireInv c s) : WireInv c (drainTcp s).2 := by
  unfold drainTcp
  split
  · exact h
  · next out rest hs =>
    have htcp : ∀ x ∈ rest, OutWire x := fun x hx => h.tcp x (by rw [hs]; exact List.mem_cons_of_mem _ hx)
    split
    · exact ⟨h.data, fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        split <;> exact h.pending y hy, h.streams, h.slots, htcp⟩
    · exact ⟨h.data, h.pending, h.streams, fun x hx => h.slots x (List.mem_filter.mp hx).1, htcp⟩
    · exact ⟨h.data, h.pending, h.streams, h.slots, htcp⟩

theorem wire_retry {s : State} (h : WireInv c s) {p : Pending} (hp : p ∈ s.pending)
    (tid : Fin 65536) : WireInv c (retryPending s p tid) := by
  have hq := h.pending p hp
  refine ⟨h.data, ?_, h.streams, h.slots, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    split
    · exact hq
    · exact h.pending y hy
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.tcp x hx
    · rw [List.mem_singleton.mp hx]; exact hq

theorem wire_accept {s : State} (h : WireInv c s) {p : Pending} (unit : Byte) {r : Response}
    (hok : StreamOk s p r) : WireInv c (acceptResponse s p unit r) := by
  have hb := wire_retire h p
  unfold acceptResponse
  dsimp only
  split
  · rename_i key dr hst
    split
    · exact ⟨hb.data, hb.pending, hb.streams, hb.slots, hb.tcp⟩
    · rename_i st hfind
      have hpage := hok key hst st hfind
      split
      · rename_i hmore
        refine ⟨hb.data, hb.pending, ?_, hb.slots, hb.tcp⟩
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        split
        · have := hpage.2.2.2
          simp only [hmore, ↓reduceIte] at this
          exact this.2
        · exact hb.streams y hy
      · exact ⟨hb.data, hb.pending, fun x hx => hb.streams x (List.mem_filter.mp hx).1,
          hb.slots, hb.tcp⟩
  · exact ⟨hb.data, hb.pending, fun x hx => hb.streams x (List.mem_filter.mp hx).1, hb.slots,
      hb.tcp⟩
  · exact ⟨hb.data, hb.pending, hb.streams, hb.slots, hb.tcp⟩

/-- Every transition keeps the facts. -/
theorem wire_step {s t : State} {i : Input} {o : Observation} (ht : Transition c s i o t)
    (h : WireInv c s) : WireInv c t := by
  cases ht with
  | opened => exact ⟨h.data, h.pending, h.streams, h.slots, h.tcp⟩
  | close conn => exact wire_close h conn
  | submit d conn tid unit target q _ valid =>
    exact wire_submit h d conn tid unit target valid none
  | invalid | full | submitClosed | streamFull | streamClosed | streamInvalid
  | staleSendResult | wrongProtocol | closedIndication | unusableDiscard
  | staleSuccess | staleFailure | staleParity | staleProgramming | staleError
  | unmatched | closedResponse | drainBackend | drainConfirmation =>
    exact ⟨h.data, h.pending, h.streams, h.slots, h.tcp⟩
  | startStream d conn tid unit target code =>
    have hbase : WireInv c { s with streams := s.streams ++
        [⟨s.nextKey, d, conn, unit, target, code, 0, [], true⟩] } := by
      refine ⟨h.data, h.pending, ?_, h.slots, h.tcp⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h.streams x hx
      · rw [List.mem_singleton.mp hx]; simp
    exact wire_submit hbase d conn tid unit target (valid_devId code (o := 0) (by simp)) _
  | continueStream st tid member =>
    have hbase : WireInv c { s with streams := s.streams.map (fun x =>
        if x.key = st.key then { x with pending := true } else x) } := by
      refine ⟨h.data, h.pending, ?_, h.slots, h.tcp⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      split
      · exact h.streams y hy
      · exact h.streams y hy
    exact wire_submit hbase _ _ tid _ _ (valid_devId st.code (h.streams st member)) _
  | retry p tid member => exact wire_retry h member tid
  | sendOk p => exact wire_phases h _ (fun x => by split <;> rfl)
  | sendFailed p => exact wire_fail h p _
  | tick delta => exact wire_tick h delta
  | busyDecoded conn tid unit q _ valid => exact wire_busy h conn tid unit (functionCode_lt valid)
  | busyRejected conn tid unit fc => exact wire_busy h conn tid unit fc.isLt
  | busySerial conn tid unit fc _ serial =>
    exact wire_busy h conn tid unit (by simp at serial; omega)
  | busyInvalid conn tid unit fcb =>
    exact wire_busy h conn tid unit (Nat.mod_lt _ (by decide))
  | invalidFunction conn tid unit fcb =>
    exact wire_refuse h conn tid unit (Nat.mod_lt _ (by decide)) 1
  | serialOnly conn tid unit fc _ serial =>
    exact wire_refuse h conn tid unit (by simp at serial; omega) 1
  | unsupported conn tid unit q _ valid =>
    exact wire_refuse h conn tid unit (functionCode_lt valid) 1
  | rejectedUnsupported conn tid unit fc => exact wire_refuse h conn tid unit fc.isLt 1
  | rejected conn tid unit fc reason probes code => exact wire_refuse h conn tid unit fc.isLt code
  | accept conn tid unit q _ valid _ supported =>
    refine ⟨h.data, h.pending, h.streams, ?_, h.tcp⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.slots x hx
    · rw [List.mem_singleton.mp hx]; exact ⟨valid, supported⟩
  | addressError slot q waiting =>
    exact wire_finish h slot h.data (exception_wire (functionCode_lt (waiting_wire h waiting).1) 2)
  | stateError slot q waiting =>
    exact wire_finish h slot h.data (exception_wire (functionCode_lt (waiting_wire h waiting).1) 1)
  | valueError slot q waiting =>
    exact wire_finish h slot h.data (exception_wire (functionCode_lt (waiting_wire h waiting).1) 3)
  | success slot q m r waiting _ value _ effect model =>
    obtain ⟨hv, hs⟩ := waiting_wire h waiting
    exact wire_finish h slot model ⟨q, hv, executes_wire hs h.data model value effect⟩
  | failure slot q m waiting _ _ _ _ model =>
    exact wire_finish h slot model (exception_wire (functionCode_lt (waiting_wire h waiting).1) 4)
  | memoryParity slot q waiting =>
    exact wire_finish h slot h.data (exception_wire (functionCode_lt (waiting_wire h waiting).1) 8)
  | programming slot q code waiting =>
    exact wire_finish h slot h.data
      (exception_wire (functionCode_lt (waiting_wire h waiting).1) code)
  | queueResponse slot r member ready =>
    refine ⟨h.data, h.pending, h.streams, h.slots, ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.tcp x hx
    · rw [List.mem_singleton.mp hx]
      have := h.slots slot member
      rw [ready] at this
      exact this
  | application m wrong model => exact ⟨model, h.pending, h.streams, h.slots, h.tcp⟩
  | responseProtocol conn a p => exact wire_fail h p _
  | response conn tid unit p r _ _ _ good => exact wire_accept h unit good.2.2
  | badResponse conn tid unit p => exact wire_fail h p _
  | codecResponseError conn tid unit p => exact wire_fail h p _
  | drainTcp => exact wire_drain h

theorem wire_initial (c : Config) {data : DataModel}
    (h : data.WellFormed c.caps.supportsIdentification) : WireInv c (initial data) :=
  ⟨h, by simp [initial], by simp [initial], by simp [initial], by simp [initial]⟩

/-- Every queued output of a reachable state has bytes [APP 4.1; TCP 3.1.3,
4.4.1.2, 4.4.2.5]. -/
theorem reach_outputs_encodable {data : DataModel}
    (hd : data.WellFormed c.caps.supportsIdentification) {s : State}
    (h : Relation.ReflTransGen (fun s t : State => ∃ i o, Transition c s i o t) (initial data) s) :
    ∀ out ∈ s.tcp, ∃ w, OutboundBytes out w := by
  have hw : WireInv c s := by
    induction h with
    | refl => exact wire_initial c hd
    | tail _ step ih => obtain ⟨_, _, hs⟩ := step; exact wire_step hs ih
  exact fun out hout => outWire_bytes (hw.tcp out hout)

open Spec.Interface in
/-- An engine meeting its obligations writes bytes for every output it
queues, and so for every output it drains [TCP 4.4.1.1, 4.4.2.5]. -/
theorem engine_outputs_encodable {σ : Type} {e : Engine σ} (h : EngineObligations c e)
    {s : σ} (reach : e.Reachable c s) : ∀ out ∈ (e.view s).tcp, (e.encode out).isSome := by
  have hw : WireInv c (e.view s) := by
    induction reach with
    | start data hd => rw [h.start data hd]; exact wire_initial c hd
    | step s i hs hi ih => exact wire_step (h.step s i hs hi) ih
  exact fun out hout => h.encodeComplete out (outWire_bytes (hw.tcp out hout))

open Spec.Interface in
theorem drained_encodable {σ : Type} {e : Engine σ} (h : EngineObligations c e)
    {s : σ} (reach : e.Reachable c s) {out : TcpOutput}
    (hd : (e.step s .drainTcp).1 = .tcp (some out)) : (e.encode out).isSome := by
  have inv : ∀ v obs t, Transition c v .drainTcp obs t → obs = .tcp (drainTcp v).1 := by
    intro v obs t ht
    cases ht
    rfl
  have hobs := inv _ _ _ (h.step s .drainTcp reach ⟨_, _, .drainTcp (e.view s)⟩)
  rw [hd] at hobs
  have hmem : out ∈ (e.view s).tcp := by
    simp only [Observation.tcp.injEq] at hobs
    unfold drainTcp at hobs
    split at hobs
    · cases hobs
    · next o rest heq =>
      simp only [Option.some.injEq] at hobs
      rw [heq, hobs]
      exact List.mem_cons_self
  exact engine_outputs_encodable h reach out hmem

#print axioms outWire_bytes
#print axioms executes_wire
#print axioms wire_step
#print axioms reach_outputs_encodable
#print axioms engine_outputs_encodable
#print axioms drained_encodable

/-- The review's counterexample is no longer a step: while a private
function's transaction executes, no success can queue a reply with 253 data
octets, which no PDU carries (`Modbus.RoundTrip.other_253`). With 252 the
reply fits (`Modbus.RoundTrip.other_252`), and the adapter admits it
(`Spec.Adapters.other_extension_preserves`). -/
theorem reply_253_refused {s t : State} {slot : Slot} {q : Request} {m : DataModel}
    {fc key : Nat} {d : Bytes} {o : Observation} (waiting : Waiting s slot q) (hk : slot.key = key)
    (hd : d.length = 253) : ¬Transition c s (.success key m (.other fc d)) o t := by
  intro ht
  cases ht with
  | success _ q' _ _ _ _ _ _ effect =>
    obtain ⟨-, he⟩ := effect
    cases q' <;> simp at he
    case other fc' x =>
      obtain ⟨d', ⟨rfl, rfl⟩, hd'⟩ := he
      omega
  | staleSuccess _ _ _ stale =>
    exact stale slot waiting.1 hk q waiting.2.1

#print axioms reply_253_refused
end Spec.Outbound
