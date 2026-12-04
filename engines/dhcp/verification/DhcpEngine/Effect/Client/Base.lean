import FictionetEngineDhcp
import DhcpEngine.Effect.Values.Decode
import DhcpEngine.Effect.Values.Address
import DhcpEngine.Effect.Values.Times
import DhcpEngine.Effect.Send.Defs
import DhcpEngine.Effect.Send.Timers
import DhcpBehavior
import DhcpRfc
import DhcpIndex
import Queue
import StorageLaws

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineClient

variable {B E M V D W S : Type}

/-! ## Spec conversions -/

/-- Convert a translated `U8` to `UInt8`. -/
abbrev ofU8 (x : U8) : UInt8 := ⟨x.bv⟩

/-- Convert a list of translated `U8` to `Dhcp.Bytes`. -/
abbrev ofBytes (l : List U8) : Dhcp.Bytes := l.map ofU8

/-- Convert a translated `U32` to `Dhcp.IPv4`. -/
abbrev ofU32 (x : U32) : Dhcp.IPv4 := UInt32.ofNat x.val

/-- Convert a translated `U16` to `UInt16`. -/
abbrev ofU16 (x : U16) : UInt16 := UInt16.ofNat x.val

/-- Map engine `Phase` to RFC `Dhcp.ClientPhase`. -/
def phaseOf : Phase → Dhcp.ClientPhase
  | .Init => .init
  | .InitReboot => .initReboot
  | .Selecting => .selecting
  | .Requesting => .requesting
  | .Bound => .bound
  | .Renewing => .renewing
  | .Rebinding => .rebinding
  | .Rebooting => .rebooting
  | .Informing => .informing
  | .Informed => .informed
  | .Stopped => .init

/-- Map engine `Lease` to RFC `Dhcp.Lease`. -/
def leaseOf {B : Type} (l : Lease B) : Dhcp.Lease where
  addr := ofU32 l.configuration.address
  server := ofU32 l.server
  t1 := l.t1.map (·.val)
  t2 := l.t2.map (·.val)
  expiry := l.expires.map (·.val)

/-- State refinement relation tying an engine `Client` to a spec `Dhcp.ClientState`.
The client identifier is read from the configuration's values arena. -/
structure ClientRefines {OFFERS OUT : Usize} (inst : Memory M V D W S)
    (c : Client B M V D W S OFFERS OUT) (s : Dhcp.ClientState) : Prop where
  phase : s.phase = phaseOf c.phase
  htype : s.htype = ofU8 c.config.htype
  hw : s.hw = ofBytes (DhcpEngineSend.hwOf c.config)
  client_id : ∀ vals, inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c.arenas.values = ok vals →
    s.clientId = (DhcpEngineSend.clientIdOf c.config vals.val).map ofBytes
  xid : s.xid = ofU32 c.xid
  lease : s.lease = c.lease.map leaseOf
  inform_addr : c.phase = Phase.Informing → s.informAddr = c.inform_address.map ofU32

theorem ofU32_inj {a b : U32} (h : ofU32 a = ofU32 b) : a = b := by
  apply UScalar.eq_of_val_eq
  have ha : a.val < 2 ^ 32 := by scalar_tac
  have hb : b.val < 2 ^ 32 := by scalar_tac
  have hv := congrArg UInt32.toNat h
  simp only [ofU32, UInt32.toNat_ofNat'] at hv
  omega

theorem ofU32_eq_iff (a b : U32) : ofU32 a = ofU32 b ↔ a = b :=
  ⟨ofU32_inj, fun h => by rw [h]⟩

theorem ofU8_inj {a b : U8} (h : ofU8 a = ofU8 b) : a = b := by
  apply UScalar.eq_of_val_eq
  have := congrArg UInt8.toNat h
  simpa [ofU8] using this

theorem ofBytes_eq_iff (a b : List U8) : ofBytes a = ofBytes b ↔ a = b := by
  constructor
  · intro h
    induction a generalizing b with
    | nil => cases b <;> simp_all [ofBytes]
    | cons x xs ih =>
      cases b with
      | nil => simp [ofBytes] at h
      | cons y ys =>
        simp only [ofBytes, List.map_cons, List.cons.injEq] at h
        exact congrArg₂ List.cons (ofU8_inj h.1) (ih ys h.2)
  · intro h; rw [h]

/-! ## Common helper lemmas on translated primitives -/

theorem limit_eq : LIMIT = ok 4611686018427387904#u64 := by
  unfold LIMIT
  obtain ⟨z, hz, hzv, -⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec 1#u64 62#i32 (by decide) (by decide))
  rw [hz]
  congr 1
  apply UScalar.eq_of_val_eq
  simp [U64.size, U64.numBits, IScalar.toNat] at hzv
  simpa using hzv

theorem limit_val : (4611686018427387904#u64).val = 2 ^ 62 := by decide

theorem within_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    Client.within asRef cl inst self =
      ok ((self.now ≤ 4611686018427387904#u64) &&
          (self.entropy_index ≤ 4611686018427387904#u64) &&
          (self.tries ≤ 4611686018427387904#u64)) := by
  unfold Client.within
  rw [limit_eq, bind_ok]

theorem within_true {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (ht : self.tries.val ≤ 2 ^ 62) :
    Client.within asRef cl inst self = ok true := by
  rw [within_spec]
  have h1 : self.now ≤ 4611686018427387904#u64 :=
    (UScalar.le_equiv _ _).2 (by simpa [limit_val] using hn)
  have h2 : self.entropy_index ≤ 4611686018427387904#u64 :=
    (UScalar.le_equiv _ _).2 (by simpa [limit_val] using he)
  have h3 : self.tries ≤ 4611686018427387904#u64 :=
    (UScalar.le_equiv _ _).2 (by simpa [limit_val] using ht)
  simp [h1, h2, h3]

theorem reached_spec (now : U64) (target : Option U64) :
    reached now target = ok (match target with | none => false | some t => decide (t ≤ now)) := by
  unfold reached
  cases target <;> rfl

theorem reached_iff_ltT (now : U64) (target : Option U64) :
    reached now target = ok (!Dhcp.ltT (some now.val) (target.map (·.val))) := by
  rw [reached_spec]
  cases target with
  | none => rfl
  | some t =>
    simp only [Option.map_some, Dhcp.ltT]
    congr 1
    by_cases h : t.val ≤ now.val
    · have ht : t ≤ now := (UScalar.le_equiv _ _).2 h
      have hlt : ¬ (now.val < t.val) := by omega
      simp [ht, hlt]
    · have ht : ¬ (t ≤ now) := fun h' => h ((UScalar.le_equiv _ _).1 h')
      have hlt : now.val < t.val := by omega
      simp [ht, hlt]

theorem output_room_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs)
    (hOUT : 6 ≤ OUT.val) (hlen : xs.length + 6 ≤ OUT.val) :
    Client.output_room asRef cl inst self = ok true := by
  unfold Client.output_room
  have hge : OUT ≥ 6#usize := (UScalar.le_equiv _ _).2 (by simpa using hOUT)
  simp only [hge, ↓reduceIte]
  obtain ⟨n, hn, hnv⟩ := QueueProofs.len_spec self.outputs xs hq
  rw [hn, bind_ok]
  obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (Usize.sub_spec (x := OUT) (y := 6#usize) (by scalar_tac))
  rw [hr, bind_ok]
  have h6 : (6#usize).val = 6 := rfl
  have hle : n ≤ r := (UScalar.le_equiv _ _).2 (by omega)
  simp [hle]

theorem push_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (item : Output B)
    (hroom : xs.length < OUT.val) :
    ∃ q', Client.push asRef cl inst self item = ok { self with outputs := q' } ∧
      QueueProofs.Holds q' (xs ++ [item]) := by
  unfold Client.push
  obtain ⟨r, q', hp, hres⟩ := QueueProofs.push_spec self.outputs xs hq item
  rcases hres with ⟨-, -, hq'⟩ | ⟨hfull, -⟩
  · exact ⟨q', by rw [hp, bind_ok]; rfl, hq'⟩
  · omega

theorem notice_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (n : Notice B)
    (hroom : xs.length < OUT.val) :
    ∃ q', Client.notice asRef cl inst self n = ok { self with outputs := q' } ∧
      QueueProofs.Holds q' (xs ++ [.Notice n]) :=
  push_spec asRef cl inst self xs hq (.Notice n) hroom

theorem draw_spec {E : Type} (EInst : Entropy E) (entropy : E) (index upper : U64)
    (x : U64) (hb : EInst.bounded entropy index upper = ok x) :
    ∃ y, draw EInst entropy index upper = ok y ∧ y.val ≤ upper.val := by
  unfold draw
  rw [hb, bind_ok]
  by_cases h : x > upper
  · exact ⟨upper, by simp [h], Nat.le_refl _⟩
  · have hle : x.val ≤ upper.val := by
      have : ¬ (upper.val < x.val) := fun hlt => h ((UScalar.lt_equiv _ _).2 hlt)
      omega
    exact ⟨x, by simp [h], hle⟩

theorem clear_offers_loop_spec {OFFERS OUT : Usize}
    (self : Client B M V D W S OFFERS OUT) (i : Usize) (hi : i.val ≤ OFFERS.val) :
    ∃ a, Client.clear_offers_loop self i = ok { self with offers := a } := by
  have hdec : ∀ k (self : Client B M V D W S OFFERS OUT) (i : Usize),
      OFFERS.val - i.val = k → i.val ≤ OFFERS.val →
      ∃ a, Client.clear_offers_loop self i = ok { self with offers := a } := by
    intro k
    induction k with
    | zero =>
      intro self i hk hi
      rw [Client.clear_offers_loop]
      have hnlt : ¬ (i < OFFERS) := fun h => by
        have := (UScalar.lt_equiv _ _).1 h; omega
      exact ⟨self.offers, by simp [hnlt]⟩
    | succ k ih =>
      intro self i hk hi
      rw [Client.clear_offers_loop]
      have hlt : i < OFFERS := (UScalar.lt_equiv _ _).2 (by omega)
      simp only [hlt, ↓reduceIte]
      have hlen : i.val < self.offers.val.length := by rw [self.offers.property]; omega
      have hidx : Array.index_usize self.offers i = ok self.offers.val[i.val] := by
        simp [Array.index_usize, List.getElem?_eq_getElem hlen]
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp only [Array.index_mut_usize, hidx, bind_tc_ok, hi1, bind_ok]
      obtain ⟨a, ha⟩ := ih { self with offers := self.offers.set i none } i1
        (by have : (1#usize).val = 1 := rfl; omega)
        (by have : (1#usize).val = 1 := rfl; omega)
      exact ⟨a, ha⟩
  exact hdec (OFFERS.val - i.val) self i rfl hi

theorem clear_offers_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    ∃ a, Client.clear_offers asRef cl inst self = ok { self with offer_count := 0#usize, offers := a } := by
  unfold Client.clear_offers
  obtain ⟨a, ha⟩ := clear_offers_loop_spec self 0#usize (by scalar_tac)
  exact ⟨a, by rw [ha, bind_ok]⟩

theorem restart_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E) (delay : U64)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (hd : delay.val ≤ 10000)
    (x : U64) (hb : EInst.bounded entropy self.entropy_index 9000#u64 = ok x) :
    ∃ t ei' a, Client.restart asRef cl inst EInst self entropy delay =
      ok { self with
        next_at := some t,
        choose_at := none,
        phase := Phase.Init,
        entropy_index := ei',
        tries := 0#u64,
        known_tried := false,
        inform_address := none,
        offer_count := 0#usize,
        lease := none,
        candidate := none,
        chosen := none,
        remembered := none,
        offers := a } ∧
      ei'.val = self.entropy_index.val + 1 ∧
      self.now.val + delay.val + 1000 ≤ t.val ∧
      t.val ≤ self.now.val + delay.val + 10000 := by
  unfold Client.restart
  obtain ⟨j, hj, hjv⟩ := draw_spec EInst entropy self.entropy_index 9000#u64 x hb
  rw [hj, bind_ok]
  obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (U64.add_spec (x := self.now) (y := delay) (by scalar_tac))
  rw [hi, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (U64.add_spec (x := i) (y := 1000#u64) (by scalar_tac))
  rw [hi1, bind_ok]
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (U64.add_spec (x := i1) (y := j) (by scalar_tac))
  rw [hi2, bind_ok]
  obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
    (U64.add_spec (x := self.entropy_index) (y := 1#u64) (by scalar_tac))
  rw [hi3, bind_ok]
  obtain ⟨a, ha⟩ := clear_offers_spec asRef cl inst { self with
    next_at := some i2, phase := Phase.Init, entropy_index := i3,
    lease := none, candidate := none, chosen := none, remembered := none }
  rw [ha, bind_ok]
  have h1000 : (1000#u64).val = 1000 := rfl
  have h9000 : (9000#u64).val = 9000 := rfl
  have h1 : (1#u64).val = 1 := rfl
  exact ⟨i2, i3, a, ⟨rfl, by omega, by omega, by omega⟩⟩

theorem same_u8_loop_spec (a b : Slice U8) (heq : a.val.length = b.val.length)
    (equal : Bool) (i : Usize) (hi : i.val ≤ a.val.length) :
    same_loop U8.Insts.Fictionet_engine_dhcpSame a b equal i =
      ok (equal && decide (a.val.drop i.val = b.val.drop i.val)) := by
  have hdec : ∀ k (equal : Bool) (i : Usize),
      a.val.length - i.val = k → i.val ≤ a.val.length →
      same_loop U8.Insts.Fictionet_engine_dhcpSame a b equal i =
        ok (equal && decide (a.val.drop i.val = b.val.drop i.val)) := by
    intro k
    induction k with
    | zero =>
      intro equal i hk hi
      rw [same_loop]
      have hlena : (Slice.len a).val = a.val.length := by simp [Slice.len]
      have hnlt : ¬ (i < Slice.len a) := fun h => by
        have := (UScalar.lt_equiv _ _).1 h; omega
      simp only [hnlt, ↓reduceIte]
      have h1 : a.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      have h2 : b.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [h1, h2]
    | succ k ih =>
      intro equal i hk hi
      rw [same_loop]
      have hlena : (Slice.len a).val = a.val.length := by simp [Slice.len]
      have hlt : i < Slice.len a := (UScalar.lt_equiv _ _).2 (by omega)
      simp only [hlt, ↓reduceIte]
      have hia : i.val < a.val.length := by omega
      have hib : i.val < b.val.length := by omega
      have hxa : Slice.index_usize a i = ok a.val[i.val] := by
        simp [Slice.index_usize, List.getElem?_eq_getElem hia]
      have hxb : Slice.index_usize b i = ok b.val[i.val] := by
        simp [Slice.index_usize, List.getElem?_eq_getElem hib]
      have hsame : U8.Insts.Fictionet_engine_dhcpSame.same a.val[i.val] b.val[i.val] =
          ok (decide (a.val[i.val] = b.val[i.val])) := rfl
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp only [hxa, hxb, hsame, hi2, bind_ok]
      have h1 : (1#usize).val = 1 := rfl
      rw [ih (equal && decide (a.val[i.val] = b.val[i.val])) i2 (by omega) (by omega)]
      rw [hi2v, h1]
      have hda : a.val.drop i.val = a.val[i.val] :: a.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons hia
      have hdb : b.val.drop i.val = b.val[i.val] :: b.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons hib
      rw [hda, hdb]
      cases equal <;> by_cases hx : a.val[i.val] = b.val[i.val] <;>
        by_cases hr : a.val.drop (i.val + 1) = b.val.drop (i.val + 1) <;>
        simp only [hx, hr, List.cons.injEq, and_true, and_false,
          decide_true, decide_false, Bool.and_true, Bool.and_false]
  exact hdec (a.val.length - i.val) equal i rfl hi

theorem same_u8_spec (a b : Slice U8) :
    same U8.Insts.Fictionet_engine_dhcpSame a b = ok (decide (a.val = b.val)) := by
  unfold same
  by_cases hlen : Slice.len a = Slice.len b
  · have hl : a.val.length = b.val.length := by
      have := congrArg UScalar.val hlen
      simpa [Slice.len] using this
    simp only [bne_iff_ne, ne_eq, hlen, not_true_eq_false, ↓reduceIte]
    rw [same_u8_loop_spec a b hl true 0#usize (by scalar_tac)]
    simp
  · have hl : a.val.length ≠ b.val.length := fun he => hlen (UScalar.eq_of_val_eq (by
      simpa [Slice.len] using he))
    have hne : a.val ≠ b.val := fun h => hl (congrArg List.length h)
    simp [hlen, hne]

/-! ## Option lookup and `Client.identified` ↔ `Dhcp.ClientState.matches` -/

/-- The scratch arena's laws. -/
abbrev ScratchLawful (inst : Memory M V D W S) : Prop :=
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ScratchSliceU8Inst
    inst.coreconvertAsMutSelf_ScratchSliceU8Inst

/-- The values arena's laws. -/
abbrev ValuesLawful (inst : Memory M V D W S) : Prop :=
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ValuesSliceU8Inst
    inst.coreconvertAsMutSelf_ValuesSliceU8Inst

/-- `hardware`: the first `hlen` octets of 'chaddr'. -/
theorem hardware_spec (cfg : ClientConfig) :
    ∃ s, hardware cfg = ok s ∧ s.val = DhcpEngineSend.hwOf cfg := by
  unfold hardware
  have hcast : lift (UScalar.cast .Usize cfg.hlen) = ok (UScalar.cast .Usize cfg.hlen) := rfl
  rw [hcast, bind_ok]
  have hv : (UScalar.cast .Usize cfg.hlen).val = cfg.hlen.val := by scalar_tac
  have hlen : cfg.chaddr.val.length = 16 := cfg.chaddr.property
  by_cases h : UScalar.cast .Usize cfg.hlen ≤ 16#usize
  · have h' : cfg.hlen.val ≤ 16 := by
      have := (UScalar.le_equiv _ _).1 h
      simp only [hv] at this
      simpa using this
    have hle : (UScalar.cast .Usize cfg.hlen).val ≤ (Array.to_slice cfg.chaddr).length := by
      simp [Array.to_slice, Slice.length, hlen, hv, h']
    simp only [h, ↓reduceIte, Array.index_SliceIndexRangeToUsizeSlice,
      core.slice.index.SliceIndexRangeToUsizeSlice.index, hle]
    exact ⟨_, rfl, by simp [List.slice, Array.to_slice, DhcpEngineSend.hwOf, hv]⟩
  · have h' : 16 < cfg.hlen.val := by
      have hn : ¬ (UScalar.cast .Usize cfg.hlen).val ≤ (16#usize).val :=
        fun hh => h ((UScalar.le_equiv _ _).2 hh)
      simp only [hv] at hn
      simp at hn
      omega
    simp only [h, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    simp only [Array.to_slice, DhcpEngineSend.hwOf]
    rw [List.take_of_length_le (by omega)]
    exact Slice.from_val _ _

/-- `inside`: the span lies in the arena. -/
theorem inside_spec (values : Slice U8) (span : server.config.Span) :
    inside values span = ok (decide (span.start.val + span.length.val ≤ values.val.length)) := by
  unfold inside
  have hl : (Slice.len values).val = values.val.length := by simp [Slice.len]
  by_cases h1 : span.start > Slice.len values
  · have hlt : values.val.length < span.start.val := by
      have := (UScalar.lt_equiv _ _).1 h1
      omega
    simp only [h1, ↓reduceIte, Result.ok.injEq]
    symm
    simp only [decide_eq_false_iff_not]
    omega
  · have hle : span.start.val ≤ values.val.length := by
      have : ¬ (Slice.len values).val < span.start.val := fun hh => h1 ((UScalar.lt_equiv _ _).2 hh)
      omega
    simp only [h1, ↓reduceIte]
    obtain ⟨d, hd, hdv⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := Slice.len values) (y := span.start) (by scalar_tac))
    rw [hd, bind_ok, Result.ok.injEq]
    apply decide_eq_decide.mpr
    rw [UScalar.le_equiv, hdv.1, hl]
    omega

/-- `span_octets`: the octets of a span, none when it does not lie in the arena. -/
theorem span_octets_spec (values : Slice U8) (span : server.config.Span) :
    ∃ s, span_octets values span = ok s ∧ s.val = DhcpEngineSend.spanOctets values.val span := by
  unfold span_octets
  rw [inside_spec, bind_ok]
  by_cases h : span.start.val + span.length.val ≤ values.val.length
  · simp only [h, decide_true, ↓reduceIte]
    obtain ⟨e, he, hev⟩ := Library.ok_of_spec
      (Usize.add_spec (x := span.start) (y := span.length) (by scalar_tac))
    rw [he, bind_ok]
    obtain ⟨sub, hsub, hsubv⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := span.start, «end» := e } values (by scalar_tac) (by scalar_tac))
    simp only [core.slice.index.Slice.index, hsub]
    refine ⟨sub, rfl, ?_⟩
    rw [hsubv.1, hev]
    simp [DhcpEngineSend.spanOctets, h, List.slice]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨sub, hsub, hsubv⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := 0#usize } values (by scalar_tac))
    simp only [core.slice.index.Slice.index, hsub]
    refine ⟨sub, rfl, ?_⟩
    rw [hsubv.1]
    simp [DhcpEngineSend.spanOctets, h, List.slice]

/-- `identifier_is`: `x` is the client identifier the configuration sends. -/
theorem identifier_is_spec (cfg : ClientConfig) (values x : Slice U8) :
    identifier_is cfg values x =
      ok (decide (DhcpEngineSend.clientIdOf cfg values.val = some x.val)) := by
  unfold identifier_is DhcpEngineSend.clientIdOf
  cases hc : cfg.client_id with
  | Absent => simp
  | Octets id =>
    obtain ⟨s, hs, hsv⟩ := span_octets_spec values id
    simp only [hs, bind_ok, same_u8_spec, hsv, Option.some.injEq]
  | Hardware =>
    obtain ⟨hw, hhw, hhwv⟩ := hardware_spec cfg
    have hlenx : (Slice.len x).val = x.val.length := by simp [Slice.len]
    cases hx : x.val with
    | nil =>
      have h0 : Slice.len x = 0#usize := by
        apply UScalar.eq_of_val_eq
        rw [hlenx, hx]
        rfl
      simp [h0]
    | cons a t =>
      have h0 : ¬ Slice.len x = 0#usize := by
        intro h0
        have := congrArg UScalar.val h0
        rw [hlenx, hx] at this
        simp at this
      have hpos : 0 < x.val.length := by rw [hx]; simp
      have hidx : Slice.index_usize x 0#usize = ok a := by
        simp [Slice.index_usize, hx]
      have hfrom : core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8) x { start := 1#usize } =
          ok (x.drop 1#usize) := by
        simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst,
          core.slice.index.SliceIndexRangeFromUsizeSlice.index]
        have h1 : (1#usize).val ≤ x.length := by
          simp only [Slice.length]
          rw [hx]
          simp
        simp [hx]
      simp only [h0, ↓reduceIte, hidx, bind_ok, hhw, hfrom, same_u8_spec, hhwv]
      simp only [Option.some.injEq]
      have h1v : (1#usize).val = 1 := rfl
      by_cases ha : a = cfg.htype
      · subst ha
        simp [h1v, hx]
      · have ha' : cfg.htype ≠ a := fun h => ha h.symm
        simp [h1v, hx, ha, ha']

/-! ## Option lookup and `Client.identified` ↔ `Dhcp.ClientState.matches` -/

/-- Match predicate for `Client.locate`: relates the returned `dhcp.Located`
variant to the decoded message's option `code`. -/
def LocateMatch (decoded : Dhcp.Reading) (sl sc' : Slice U8) (code : U8) : dhcp.Located → Prop
  | .Absent => decoded.msg.opts (ofU8 code) = none
  | .At pos n => pos.val + n.val ≤ sl.val.length ∧
      decoded.msg.opts (ofU8 code) = some (ofBytes (sl.val.slice pos.val (pos.val + n.val)))
  | .Held n => n.val ≤ sc'.val.length ∧
      decoded.msg.opts (ofU8 code) = some (ofBytes (sc'.val.take n.val))
  | .NoRoom => False

/-- Result of `Client.locate`: locates option `code` in a received message,
updating only the scratch arena while preserving its length. -/
structure LocateResult {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (inst : Memory M V D W S) (c : Client B M V D W S OFFERS OUT)
    (message : Received B) (sl : Slice U8) (code : U8) where
  decoded : Dhcp.Reading
  located : dhcp.Located
  scratch' : S
  scratch_slice : Slice U8
  decode_ok : Dhcp.decode (ofBytes sl.val) = .ok decoded
  result : Client.locate asRef cl inst c message code =
    ok (located, { c with arenas := { c.arenas with scratch := scratch' } })
  scratch_ref : inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref scratch' = ok scratch_slice
  scratch_ge : sl.val.length ≤ scratch_slice.val.length
  scratch_len : ∀ sc0, inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref c.arenas.scratch = ok sc0 →
    scratch_slice.val.length = sc0.val.length
  matches_opt : LocateMatch decoded sl scratch_slice code located

theorem locate_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (message : Received B) (sl : Slice U8) (code : U8)
    (hasRef : asRef.as_ref message.payload = ok sl)
    (hdec : dhcp.decode sl = ok (.Ok message.reading))
    (idx0 : dhcp.Index)
    (hidx : dhcp.Index.build idx0 sl message.reading.overload = ok self.index)
    (hlaw : ScratchLawful inst)
    (hscr : ∀ sc, inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref self.arenas.scratch = ok sc →
      sl.val.length ≤ sc.val.length) :
    Nonempty (LocateResult asRef cl inst self message sl code) := by
  obtain ⟨sc, back, hr, ⟨hm, hback⟩⟩ := hlaw self.arenas.scratch
  have hscr' : sl.val.length ≤ sc.val.length := hscr sc hr
  obtain ⟨rd, idx', r, ⟨out', hrd, hb, ⟨hhas, hlo, hmatch⟩⟩⟩ :=
    DhcpRfc.locate_rfc sl sc message.reading idx0 code hdec hscr'
  rw [hidx, Result.ok.injEq] at hb
  subst hb
  cases hopt : rd.msg.opts (ofU8 code) with
  | none =>
    exact ⟨{
      decoded := rd
      located := .Absent
      scratch' := self.arenas.scratch
      scratch_slice := sc
      decode_ok := hrd
      result := by
        unfold Client.locate
        rw [hhas, bind_ok]
        simp [hopt]
      scratch_ref := hr
      scratch_ge := hscr'
      scratch_len := fun sc0 h0 => by
        rw [hr, Result.ok.injEq] at h0
        rw [h0]
      matches_opt := hopt
    }⟩
  | some val =>
    obtain ⟨rd2, hrd2, -, ⟨h240, hmax⟩⟩ := DhcpRfc.accepted sl message.reading hdec
    obtain ⟨idx2, hb2, hix2⟩ := DhcpIndex.build_spec idx0 sl message.reading.overload h240 hmax
    rw [hidx, Result.ok.injEq] at hb2
    subst hb2
    obtain ⟨r2, out2, hlo2, ⟨hlen2, hv2⟩⟩ :=
      DhcpIndex.locate_spec sl message.reading.overload self.index code sc h240 hscr' hix2
    rw [hlo, Result.ok.injEq, Prod.mk.injEq] at hlo2
    obtain ⟨rfl, rfl⟩ := hlo2
    exact ⟨{
      decoded := rd
      located := r
      scratch' := back out'
      scratch_slice := out'
      decode_ok := hrd
      result := by
        unfold Client.locate
        rw [hhas, bind_ok]
        simp [hopt, hasRef, hm, uncurry, hlo]
      scratch_ref := hback out' (by simp [Slice.length, hlen2])
      scratch_ge := by omega
      scratch_len := fun sc0 h0 => by
        rw [hr, Result.ok.injEq] at h0
        rw [← h0]
        exact hlen2
      matches_opt := by
        cases r with
        | Absent => exact hmatch
        | At pos n => exact hmatch
        | Held n => exact hmatch
        | NoRoom => exact hmatch
    }⟩

theorem identified_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (message : Received B) (sl : Slice U8)
    (hasRef : asRef.as_ref message.payload = ok sl)
    (hdec : dhcp.decode sl = ok (.Ok message.reading))
    (idx0 : dhcp.Index)
    (hidx : dhcp.Index.build idx0 sl message.reading.overload = ok self.index)
    (hlaw : ScratchLawful inst)
    (hscr : ∀ sc, inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref self.arenas.scratch = ok sc →
      sl.val.length ≤ sc.val.length)
    (vals : Slice U8)
    (hvals : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref self.arenas.values = ok vals) :
    ∃ rd b scratch',
      Dhcp.decode (ofBytes sl.val) = .ok rd ∧
      Client.identified asRef cl inst self message =
        ok (b, { self with arenas := { self.arenas with scratch := scratch' } }) ∧
      (∀ sc0 sc1, inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref self.arenas.scratch = ok sc0 →
        inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref scratch' = ok sc1 →
        sc1.val.length = sc0.val.length) ∧
      (b = true ↔
        match rd.msg.opts 61 with
        | some id => (DhcpEngineSend.clientIdOf self.config vals.val).map ofBytes = some id
        | none => rd.msg.htype = ofU8 self.config.htype ∧
            rd.msg.hwAddr = ofBytes (DhcpEngineSend.hwOf self.config)) := by
  obtain ⟨rl⟩ := locate_spec asRef cl inst self message sl 61#u8 hasRef hdec idx0 hidx hlaw hscr
  have hrd := rl.decode_ok
  have hloc := rl.result
  have hsc' := rl.scratch_ref
  have hkeep0 := rl.scratch_len
  have hmatch := rl.matches_opt
  have hkeep : ∀ sc0 sc1,
      inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref self.arenas.scratch = ok sc0 →
      inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref rl.scratch' = ok sc1 →
      sc1.val.length = sc0.val.length := by
    intro sc0 sc1 h0 h1
    rw [hsc', Result.ok.injEq] at h1
    rw [← h1]
    exact hkeep0 sc0 h0
  obtain ⟨rd2, hrd2, hmsg2, ⟨h240, -⟩⟩ := DhcpRfc.accepted sl message.reading hdec
  have hrd2' : Dhcp.decode (ofBytes sl.val) = .ok rd2 := hrd2
  rw [hrd, Except.ok.injEq] at hrd2'
  subst hrd2'
  obtain ⟨rdec, hrdec, hvdec⟩ := DhcpRfc.decode_rfc sl
  rw [hdec, Result.ok.injEq] at hrdec
  subst hrdec
  obtain ⟨rd3, hrd3, -, ⟨-, -, hhtype, ⟨hhlen, -⟩⟩⟩ := hvdec
  rw [hrd, Except.ok.injEq] at hrd3
  subst hrd3
  unfold Client.identified
  simp only [hloc, bind_ok, uncurry]
  have hvals' : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref
      ({ self with arenas := { self.arenas with scratch := rl.scratch' } } :
        Client B M V D W S OFFERS OUT).arenas.values = ok vals := hvals
  rw [hvals', bind_ok]
  cases hrl : rl.located with
  | NoRoom =>
    rw [hrl] at hmatch
    exact hmatch.elim
  | Absent =>
    rw [hrl] at hmatch
    have h61 : rl.decoded.msg.opts 61 = none := hmatch
    by_cases hht : message.reading.header.htype = self.config.htype
    · have hne : (message.reading.header.htype != self.config.htype) = false := by simp [hht]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hasRef, bind_ok]
      obtain ⟨ch, hch, hchv⟩ := DhcpValues.chaddr_spec sl (by omega)
      rw [hch, bind_ok]
      have hhlen16 : message.reading.header.hlen.val ≤ 16 := by
        unfold dhcp.decode at hdec
        obtain ⟨r1, hr1, hv1⟩ := DhcpDecode.fixed_spec sl
        rw [hr1, bind_ok] at hdec
        cases r1 with
        | Err e =>
          simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
            Result.ok.injEq, reduceCtorEq] at hdec
        | Ok hdr =>
          obtain ⟨hf, hhdr⟩ := hv1
          simp only [Library.result_branch_ok, bind_ok] at hdec
          obtain ⟨r2, hr2, hv2⟩ := DhcpDecode.areas_spec sl hf
          rw [hr2, bind_ok] at hdec
          cases r2 with
          | Err e =>
            simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
              Result.ok.injEq, reduceCtorEq] at hdec
          | Ok p =>
            obtain ⟨o, j⟩ := p
            obtain ⟨fs, ss, ha, ⟨-, hcj⟩⟩ := hv2
            simp only [Library.result_branch_ok, bind_ok] at hdec
            obtain ⟨r3, hr3, -⟩ := DhcpDecode.kind_spec j _ hcj
            simp only [uncurry, hr3, bind_ok] at hdec
            cases r3 with
            | Err e =>
              simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
                Result.ok.injEq, reduceCtorEq] at hdec
            | Ok k =>
              simp only [Library.result_branch_ok, bind_ok, Result.ok.injEq,
                core.result.Result.Ok.injEq] at hdec
              have hh : hdr = message.reading.header := congrArg dhcp.Message.header hdec
              rw [← hh]
              have hhl := hf.hlen
              have h2lt : 2 < sl.val.length := by omega
              have hbyte2 : (Dhcp.byteAt (DhcpDecode.wire sl) 2).toNat = hdr.hlen.val := by
                rw [hhdr.hlen]
                simp [Dhcp.byteAt, DhcpDecode.wire, List.getD, List.getElem?_eq_getElem h2lt,
                  DhcpRead.ofW]
              omega
      have hchlen : ch.val.length = 16 := by
        have hl := congrArg List.length hchv
        simp only [List.length_map, Dhcp.slice, List.length_take, List.length_drop] at hl
        omega
      have hcast : lift (UScalar.cast .Usize message.reading.header.hlen) =
          ok (UScalar.cast .Usize message.reading.header.hlen) := rfl
      rw [hcast, bind_ok]
      have hcastv : (UScalar.cast .Usize message.reading.header.hlen).val = message.reading.header.hlen.val := by
        scalar_tac
      have hltch : (UScalar.cast .Usize message.reading.header.hlen).val ≤ ch.val.length := by
        omega
      obtain ⟨sub, hsub, hsubv⟩ := Library.ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
          { «end» := UScalar.cast .Usize message.reading.header.hlen } ch hltch)
      simp only [core.slice.index.Slice.index, hsub, bind_ok]
      obtain ⟨hw, hhw, hhwv⟩ := hardware_spec self.config
      rw [hhw, bind_ok, same_u8_spec sub hw, bind_ok]
      refine ⟨rl.decoded, _, rl.scratch', ⟨hrd, rfl, hkeep, ?_⟩⟩
      have h61' : rl.decoded.msg.opts 61 = none := h61
      rw [h61']
      simp only [decide_eq_true_eq]
      have hsubtake : sub.val = ch.val.take message.reading.header.hlen.val := by
        rw [hsubv.1, hcastv]; simp [List.slice]
      have hhwm : rl.decoded.msg.hwAddr = ofBytes sub.val := by
        rw [hsubtake, Dhcp.Message.hwAddr, hhlen, hmsg2]
        simp only [DhcpDecode.messageOf, ofBytes, DhcpDecode.wire, List.map_take]
        exact congrArg (List.take message.reading.header.hlen.val) hchv.symm
      rw [hhwm, hhtype, hht]
      have hhteq : ({ toBitVec := self.config.htype.bv } : UInt8) = ofU8 self.config.htype := rfl
      simp only [hhteq, true_and]
      rw [← hhwv]
      exact (ofBytes_eq_iff sub.val hw.val).symm
    · have hne : (message.reading.header.htype != self.config.htype) = true := by simp [hht]
      simp only [hne, ↓reduceIte]
      refine ⟨rl.decoded, false, rl.scratch', ⟨hrd, rfl, hkeep, ?_⟩⟩
      have h61' : rl.decoded.msg.opts 61 = none := h61
      rw [h61']
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro h1
      exact False.elim (hht (ofU8_inj (hhtype.symm.trans h1)))
  | At pos n =>
    rw [hrl] at hmatch
    obtain ⟨hbound, h61⟩ := hmatch
    have h61' : rl.decoded.msg.opts 61 = some (ofBytes (sl.val.slice pos.val (pos.val + n.val))) := h61
    simp only [hasRef, bind_ok]
    obtain ⟨endPos, hend, hendv⟩ := Library.ok_of_spec (Usize.add_spec (x := pos) (y := n) (by scalar_tac))
    rw [hend, bind_ok]
    obtain ⟨sub, hsub, hsubv⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := pos, «end» := endPos } sl (by scalar_tac) (by scalar_tac))
    simp only [core.slice.index.Slice.index, hsub, bind_ok]
    rw [identifier_is_spec, bind_ok]
    refine ⟨rl.decoded, _, rl.scratch', ⟨hrd, rfl, hkeep, ?_⟩⟩
    rw [h61']
    simp only [decide_eq_true_eq]
    rw [hsubv.1, hendv]
    cases DhcpEngineSend.clientIdOf self.config vals.val with
    | none => simp
    | some id =>
      simp only [Option.map_some, Option.some.injEq]
      exact (ofBytes_eq_iff id (sl.val.slice pos.val (pos.val + n.val))).symm
  | Held n =>
    rw [hrl] at hmatch
    obtain ⟨hbound, h61⟩ := hmatch
    have h61' : rl.decoded.msg.opts 61 = some (ofBytes (rl.scratch_slice.val.take n.val)) := h61
    have hsc'' : inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref
        ({ self with arenas := { self.arenas with scratch := rl.scratch' } } :
          Client B M V D W S OFFERS OUT).arenas.scratch = ok rl.scratch_slice := hsc'
    simp only [hsc'', bind_ok]
    obtain ⟨sub, hsub, hsubv⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := n } rl.scratch_slice hbound)
    simp only [core.slice.index.Slice.index, hsub, bind_ok]
    rw [identifier_is_spec, bind_ok]
    refine ⟨rl.decoded, _, rl.scratch', ⟨hrd, rfl, hkeep, ?_⟩⟩
    rw [h61']
    simp only [decide_eq_true_eq]
    have hsubtake : sub.val = rl.scratch_slice.val.take n.val := by
      rw [hsubv.1]; simp [List.slice]
    rw [hsubtake]
    cases DhcpEngineSend.clientIdOf self.config vals.val with
    | none => simp
    | some id =>
      simp only [Option.map_some, Option.some.injEq]
      exact (ofBytes_eq_iff id (rl.scratch_slice.val.take n.val)).symm

/-- `Client.ack_for` matches `Dhcp.ClientState.requested`. -/
theorem ack_for_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (yiaddr : U32)
    (s : Dhcp.ClientState)
    (hphase : s.phase = phaseOf self.phase)
    (hnotStop : self.phase ≠ .Stopped)
    (hchosen : s.chosen.map (·.yiaddr) = self.chosen.map (fun o => ofU32 o.message.reading.header.yiaddr))
    (hrem : s.remembered.map (·.addr) = self.remembered.map (fun l => ofU32 l.configuration.address))
    (hlease : s.lease.map (·.addr) = self.lease.map (fun l => ofU32 l.configuration.address)) :
    Client.ack_for asRef cl inst self yiaddr = ok (decide (s.requested = some (ofU32 yiaddr))) := by
  unfold Client.ack_for Dhcp.ClientState.requested
  rw [hphase]
  cases hp : self.phase with
  | Stopped => exact absurd hp hnotStop
  | Init | InitReboot | Selecting | Bound | Informing | Informed =>
    simp [phaseOf]
  | Requesting =>
    simp only [phaseOf, hchosen]
    cases self.chosen with
    | none => simp
    | some o => simp [ofU32_eq_iff]
  | Rebooting =>
    simp only [phaseOf, hrem]
    cases self.remembered with
    | none => simp
    | some l => simp [ofU32_eq_iff]
  | Renewing | Rebinding =>
    simp only [phaseOf, hlease]
    cases self.lease with
    | none => simp
    | some l => simp [ofU32_eq_iff]


end DhcpEngineClient
