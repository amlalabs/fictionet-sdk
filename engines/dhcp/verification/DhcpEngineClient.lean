import FictionetEngineDhcp
import DhcpEngineValues
import DhcpEngineSend
import DhcpBehavior
import DhcpRfc
import DhcpIndex
import Queue
import StorageLaws
import DhcpEngineClientNakBackoff

/-! # DHCPv4 client state-machine proofs against `rfc/dhcp`

Proves that the Aeneas-translated DHCPv4 client engine (`engines/dhcp/src/lib.rs`)
refines the RFC 2131 / RFC 2132 / RFC 6842 client rules in `rfc/dhcp/DhcpBehavior.lean`
and `rfc/dhcp/DhcpProtoSpec.lean`:

* Low-level helpers: `same` on byte slices, `clear_offers`, `push`/`notice`,
  `locate`, `identified` ↔ `ClientState.matches`, `ack_for` ↔ `ClientState.requested`.
* Timer priority & transitions (`Client.timer`, `Client.fire`, `Client.pump`,
  `Client.tick`): `Expire` (`ClientExpiryMust` + `ClientStep.expire`),
  `Renew` at T1 (`ClientTimersMust` + `ClientStep.renew`),
  `Rebind` at T2 (`ClientTimersMust` + `ClientStep.rebind`),
  `Start` (`ClientStep.discover` / `ClientStep.reboot`),
  `GiveUp` (`ClientStep.giveUp`, `ClientStep.informGiveUp`, `InformGiveUpDue`,
  `RestartNoticeShould`).
* Receive transitions (`Client.input`, `Client.receive`):
  `Selecting` (`ClientStep.collect`, `ClientStep.selectingDiscard`),
  `Requesting`/`Rebooting`/`Renewing`/`Rebinding` (`ClientStep.nak`,
  `ClientStep.reacquire`, `ClientStep.expiredAck`, `ClientStep.unusableAck`,
  `ClientStep.discard`, candidate hold + `CheckAddress` for `ClientCheckShould`),
  `Informing` (`ClientStep.informAck`, `ClientStep.discard`),
  and discard in `Bound`/`Informed`/`Init`/`InitReboot`/`Stopped`.
* Address probe (`Client.probe`): `Clear` → `ClientStep.ackBound` + `AnnounceAddress`
  (`ClientAnnounceShould`); `InUse` → `ClientStep.ackDecline` + `DeclineRestartShould`.
* Commands (`Client.apply`, `Client.command`): `Inform`, `RenewEarly`, `Release`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineClient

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
def ClientRefines {B M V D W S : Type} {OFFERS OUT : Usize} (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (s : Dhcp.ClientState) : Prop :=
  s.phase = phaseOf self.phase ∧
  s.htype = ofU8 self.config.htype ∧
  s.hw = ofBytes (DhcpEngineSend.hwOf self.config) ∧
  (∀ vals, inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref self.arenas.values = ok vals →
    s.clientId = (DhcpEngineSend.clientIdOf self.config vals.val).map ofBytes) ∧
  s.xid = ofU32 self.xid ∧
  s.lease = self.lease.map leaseOf ∧
  (self.phase = Phase.Informing → s.informAddr = self.inform_address.map ofU32)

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

theorem within_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    Client.within asRef cl inst self =
      ok ((self.now ≤ 4611686018427387904#u64) &&
          (self.entropy_index ≤ 4611686018427387904#u64) &&
          (self.tries ≤ 4611686018427387904#u64)) := by
  unfold Client.within
  rw [limit_eq, bind_ok]

theorem within_true {B M V D W S : Type} {OFFERS OUT : Usize}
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

theorem output_room_spec {B M V D W S : Type} {OFFERS OUT : Usize}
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

theorem push_spec {B M V D W S : Type} {OFFERS OUT : Usize}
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

theorem notice_spec {B M V D W S : Type} {OFFERS OUT : Usize}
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

theorem clear_offers_loop_spec {B M V D W S : Type} {OFFERS OUT : Usize}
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

theorem clear_offers_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    ∃ a, Client.clear_offers asRef cl inst self = ok { self with offer_count := 0#usize, offers := a } := by
  unfold Client.clear_offers
  obtain ⟨a, ha⟩ := clear_offers_loop_spec self 0#usize (by scalar_tac)
  exact ⟨a, by rw [ha, bind_ok]⟩

theorem restart_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E) (delay : U64)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (hd : delay.val ≤ 2 ^ 62)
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
  exact ⟨i2, i3, a, rfl, by omega, by omega, by omega⟩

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
abbrev ScratchLawful {M V D W S : Type} (inst : Memory M V D W S) : Prop :=
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ScratchSliceU8Inst
    inst.coreconvertAsMutSelf_ScratchSliceU8Inst

/-- The values arena's laws. -/
abbrev ValuesLawful {M V D W S : Type} (inst : Memory M V D W S) : Prop :=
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

theorem locate_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (message : Received B) (sl : Slice U8) (code : U8)
    (hasRef : asRef.as_ref message.payload = ok sl)
    (hdec : dhcp.decode sl = ok (.Ok message.reading))
    (idx0 : dhcp.Index)
    (hidx : dhcp.Index.build idx0 sl message.reading.overload = ok self.index)
    (hlaw : ScratchLawful inst)
    (hscr : ∀ sc, inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref self.arenas.scratch = ok sc →
      sl.val.length ≤ sc.val.length) :
    ∃ rd l scratch' sc',
      Dhcp.decode (ofBytes sl.val) = .ok rd ∧
      Client.locate asRef cl inst self message code =
        ok (l, { self with arenas := { self.arenas with scratch := scratch' } }) ∧
      inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref scratch' = ok sc' ∧
      (sl.val.length ≤ sc'.val.length ∧
        ∀ sc0, inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref self.arenas.scratch = ok sc0 →
          sc'.val.length = sc0.val.length) ∧
      match l with
      | .Absent => rd.msg.opts (ofU8 code) = none
      | .At pos n => pos.val + n.val ≤ sl.val.length ∧
          rd.msg.opts (ofU8 code) = some (ofBytes (sl.val.slice pos.val (pos.val + n.val)))
      | .Held n => n.val ≤ sc'.val.length ∧
          rd.msg.opts (ofU8 code) = some (ofBytes (sc'.val.take n.val))
      | .NoRoom => False := by
  obtain ⟨sc, back, hr, hm, hback⟩ := hlaw self.arenas.scratch
  have hscr' : sl.val.length ≤ sc.val.length := hscr sc hr
  obtain ⟨rd, idx', r, out', hrd, hb, hhas, hlo, hmatch⟩ :=
    DhcpRfc.locate_rfc sl sc message.reading idx0 code hdec hscr'
  rw [hidx, Result.ok.injEq] at hb
  subst hb
  unfold Client.locate
  rw [hhas, bind_ok]
  cases hopt : rd.msg.opts (ofU8 code) with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    refine ⟨rd, .Absent, self.arenas.scratch, sc, hrd, rfl, hr, ⟨hscr', fun sc0 h0 => ?_⟩, hopt⟩
    rw [hr, Result.ok.injEq] at h0
    rw [h0]
  | some val =>
    simp only [Option.isSome_some, ↓reduceIte, hasRef, bind_ok, hm, uncurry]
    obtain ⟨rd2, hrd2, -, h240, hmax⟩ := DhcpRfc.accepted sl message.reading hdec
    obtain ⟨idx2, hb2, hix2⟩ := DhcpIndex.build_spec idx0 sl message.reading.overload h240 hmax
    rw [hidx, Result.ok.injEq] at hb2
    subst hb2
    obtain ⟨r2, out2, hlo2, hlen2, hv2⟩ :=
      DhcpIndex.locate_spec sl message.reading.overload self.index code sc h240 hscr' hix2
    rw [hlo, Result.ok.injEq, Prod.mk.injEq] at hlo2
    obtain ⟨rfl, rfl⟩ := hlo2
    simp only [hlo, bind_ok]
    refine ⟨rd, r, back out', out', hrd, rfl, hback out' (by simp [Slice.length, hlen2]),
      ⟨by omega, fun sc0 h0 => ?_⟩, ?_⟩
    · rw [hr, Result.ok.injEq] at h0
      rw [← h0]
      exact hlen2
    cases r with
    | Absent => exact hmatch
    | At pos n => exact hmatch
    | Held n => exact hmatch
    | NoRoom => exact hmatch

theorem identified_spec {B M V D W S : Type} {OFFERS OUT : Usize}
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
  obtain ⟨rd, l, scratch', sc', hrd, hloc, hsc', ⟨-, hkeep0⟩, hmatch⟩ :=
    locate_spec asRef cl inst self message sl 61#u8 hasRef hdec idx0 hidx hlaw hscr
  have hkeep : ∀ sc0 sc1,
      inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref self.arenas.scratch = ok sc0 →
      inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref scratch' = ok sc1 →
      sc1.val.length = sc0.val.length := by
    intro sc0 sc1 h0 h1
    rw [hsc', Result.ok.injEq] at h1
    rw [← h1]
    exact hkeep0 sc0 h0
  obtain ⟨rd2, hrd2, hmsg2, h240, -⟩ := DhcpRfc.accepted sl message.reading hdec
  have hrd2' : Dhcp.decode (ofBytes sl.val) = .ok rd2 := hrd2
  rw [hrd, Except.ok.injEq] at hrd2'
  subst hrd2'
  obtain ⟨rdec, hrdec, hvdec⟩ := DhcpRfc.decode_rfc sl
  rw [hdec, Result.ok.injEq] at hrdec
  subst hrdec
  obtain ⟨rd3, hrd3, -, -, -, hhtype, hhlen, -⟩ := hvdec
  rw [hrd, Except.ok.injEq] at hrd3
  subst hrd3
  unfold Client.identified
  simp only [hloc, bind_ok, uncurry]
  have hvals' : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref
      ({ self with arenas := { self.arenas with scratch := scratch' } } :
        Client B M V D W S OFFERS OUT).arenas.values = ok vals := hvals
  rw [hvals', bind_ok]
  cases l with
  | NoRoom => exact hmatch.elim
  | Absent =>
    have h61 : rd.msg.opts 61 = none := hmatch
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
            obtain ⟨fs, ss, ha, -, hcj⟩ := hv2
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
      refine ⟨rd, _, scratch', hrd, rfl, hkeep, ?_⟩
      have h61' : rd.msg.opts 61 = none := h61
      rw [h61']
      simp only [decide_eq_true_eq]
      have hsubtake : sub.val = ch.val.take message.reading.header.hlen.val := by
        rw [hsubv.1, hcastv]; simp [List.slice]
      have hhwm : rd.msg.hwAddr = ofBytes sub.val := by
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
      refine ⟨rd, false, scratch', hrd, rfl, hkeep, ?_⟩
      have h61' : rd.msg.opts 61 = none := h61
      rw [h61']
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro h1
      exact False.elim (hht (ofU8_inj (hhtype.symm.trans h1)))
  | At pos n =>
    dsimp only
    obtain ⟨hbound, h61⟩ := hmatch
    have h61' : rd.msg.opts 61 = some (ofBytes (sl.val.slice pos.val (pos.val + n.val))) := h61
    simp only [hasRef, bind_ok]
    obtain ⟨endPos, hend, hendv⟩ := Library.ok_of_spec (Usize.add_spec (x := pos) (y := n) (by scalar_tac))
    rw [hend, bind_ok]
    obtain ⟨sub, hsub, hsubv⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := pos, «end» := endPos } sl (by scalar_tac) (by scalar_tac))
    simp only [core.slice.index.Slice.index, hsub, bind_ok]
    rw [identifier_is_spec, bind_ok]
    refine ⟨rd, _, scratch', hrd, rfl, hkeep, ?_⟩
    rw [h61']
    simp only [decide_eq_true_eq]
    rw [hsubv.1, hendv]
    cases DhcpEngineSend.clientIdOf self.config vals.val with
    | none => simp
    | some id =>
      simp only [Option.map_some, Option.some.injEq]
      exact (ofBytes_eq_iff id (sl.val.slice pos.val (pos.val + n.val))).symm
  | Held n =>
    dsimp only
    obtain ⟨hbound, h61⟩ := hmatch
    have h61' : rd.msg.opts 61 = some (ofBytes (sc'.val.take n.val)) := h61
    have hsc'' : inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref
        ({ self with arenas := { self.arenas with scratch := scratch' } } :
          Client B M V D W S OFFERS OUT).arenas.scratch = ok sc' := hsc'
    rw [hsc'', bind_ok]
    obtain ⟨sub, hsub, hsubv⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := n } sc' hbound)
    simp only [core.slice.index.Slice.index, hsub, bind_ok]
    rw [identifier_is_spec, bind_ok]
    refine ⟨rd, _, scratch', hrd, rfl, hkeep, ?_⟩
    rw [h61']
    simp only [decide_eq_true_eq]
    have hsubtake : sub.val = sc'.val.take n.val := by
      rw [hsubv.1]; simp [List.slice]
    rw [hsubtake]
    cases DhcpEngineSend.clientIdOf self.config vals.val with
    | none => simp
    | some id =>
      simp only [Option.map_some, Option.some.injEq]
      exact (ofBytes_eq_iff id (sc'.val.take n.val)).symm

/-- `Client.ack_for` matches `Dhcp.ClientState.requested`. -/
theorem ack_for_spec {B M V D W S : Type} {OFFERS OUT : Usize}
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

/-! ## Timer priority and `Client.pump` -/

/-- Whenever a lease has reached its expiry, `Client.timer` selects `Timer.Expire`
above every other timer (RFC 2131 §3.7, §4.4.5, `ClientExpiryMust`). -/
theorem timer_expire_priority {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (l : Lease B) (exp : U64)
    (hl : self.lease = some l) (hexp : l.expires = some exp) (hdue : exp.val ≤ self.now.val) :
    Client.timer asRef cl inst self = ok (some Timer.Expire) := by
  unfold Client.timer
  rw [hl]; dsimp only
  rw [reached_spec, hexp]
  have hle : exp ≤ self.now := (UScalar.le_equiv _ _).2 hdue
  simp [hle, reached_spec]

/-- RFC 2131 §4.4.5 (`ClientExpiryMust`) directly on `Client.timer`: for ANY client
state refining `s`, whatever timer `t` `Client.timer` selects, the corresponding
`Dhcp.ClientEvent` at `self.now` obeys `Dhcp.ClientExpiryMust s` (because an expired
lease forces `Client.timer` to select `Timer.Expire`, never `Renew`/`Rebind`/`Retry`). -/
theorem timer_expiry_must_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (s : Dhcp.ClientState) (offer : Dhcp.Message) (t : Timer)
    (href : ClientRefines inst self s)
    (ht : Client.timer asRef cl inst self = ok (some t)) :
    Dhcp.ClientExpiryMust s
      ((fun x : Timer =>
        match x with
        | Timer.Expire => .expire self.now.val
        | Timer.CandidateExpire => .expire self.now.val
        | Timer.Rebind => .timeT2 self.now.val
        | Timer.Renew => .timeT1 self.now.val
        | Timer.Choose => .select offer self.now.val
        | Timer.Start => .boot none self.now.val
        | Timer.Retry => .retransmit self.now.val
        | Timer.GiveUp => .giveUp self.now.val) t) := by
  intro l x _ hsl hlexp hle
  have hselfLease := href.2.2.2.2.2.1
  rw [hsl] at hselfLease
  cases hls : self.lease with
  | none => rw [hls] at hselfLease; cases hselfLease
  | some l_eng =>
    rw [hls, Option.map_some, Option.some.injEq] at hselfLease
    subst hselfLease
    cases hexp : l_eng.expires with
    | none => simp [leaseOf, hexp] at hlexp
    | some exp =>
      simp only [leaseOf, hexp, Option.map_some, Option.some.injEq] at hlexp
      have hdue : exp.val ≤ self.now.val := by
        cases t <;> simp only [Dhcp.ClientEvent.time] at hle <;> omega
      have hpri := timer_expire_priority asRef cl inst self l_eng exp hls hexp hdue
      rw [hpri, Result.ok.injEq, Option.some.injEq] at ht
      subst ht
      rfl

/-- In `Bound` before expiry, when `t1 ≤ now`, `Client.timer` selects `Timer.Renew`, T2 or not:
BOUND moves to RENEWING at T1, and only RENEWING moves to REBINDING (RFC 2131 Figure 5,
§4.4.5). -/
theorem timer_renew_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (l : Lease B) (t1 : U64)
    (hp : self.phase = Phase.Bound) (hl : self.lease = some l) (hc : self.candidate = none)
    (hnotexp : Dhcp.ltT (some self.now.val) (l.expires.map (·.val)) = true)
    (ht1 : l.t1 = some t1) (hdue : t1.val ≤ self.now.val) :
    Client.timer asRef cl inst self = ok (some Timer.Renew) := by
  unfold Client.timer Client.timer_after_expiry
  rw [hl, hc]; dsimp only
  rw [reached_iff_ltT self.now l.expires, reached_spec self.now l.t2, reached_spec self.now l.t1,
    ht1, hnotexp]
  have hle : t1 ≤ self.now := (UScalar.le_equiv _ _).2 hdue
  simp [hp, hle]

/-- In `Renewing` before expiry, when `t2 ≤ now`, `Client.timer` selects `Timer.Rebind`. -/
theorem timer_rebind_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (l : Lease B) (t2 : U64)
    (hp : self.phase = Phase.Renewing) (hl : self.lease = some l) (hc : self.candidate = none)
    (hnotexp : Dhcp.ltT (some self.now.val) (l.expires.map (·.val)) = true)
    (ht2 : l.t2 = some t2) (hdue : t2.val ≤ self.now.val) :
    Client.timer asRef cl inst self = ok (some Timer.Rebind) := by
  unfold Client.timer Client.timer_after_expiry
  rw [hl, hc]; dsimp only
  rw [reached_iff_ltT, reached_spec, reached_spec, ht2, hnotexp]
  have hle : t2 ≤ self.now := (UScalar.le_equiv _ _).2 hdue
  simp [hp, hle]

/-- In `Init` with no lease/candidate and `next_at ≤ now`, `Client.timer` selects `Timer.Start`. -/
theorem timer_start_init_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (t : U64)
    (hp : self.phase = Phase.Init) (hl : self.lease = none) (hc : self.candidate = none)
    (hnext : self.next_at = some t) (hdue : t.val ≤ self.now.val) :
    Client.timer asRef cl inst self = ok (some Timer.Start) := by
  unfold Client.timer Client.timer_after_expiry Client.retry_timer
  rw [hl, hc]; dsimp only
  rw [hp]; dsimp only
  rw [reached_spec, hnext]
  have hle : t ≤ self.now := (UScalar.le_equiv _ _).2 hdue
  simp [hle]

/-- In `InitReboot` with no lease/candidate and `next_at ≤ now`, `Client.timer` selects `Timer.Start`. -/
theorem timer_start_reboot_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (t : U64)
    (hp : self.phase = Phase.InitReboot) (hl : self.lease = none) (hc : self.candidate = none)
    (hnext : self.next_at = some t) (hdue : t.val ≤ self.now.val) :
    Client.timer asRef cl inst self = ok (some Timer.Start) := by
  unfold Client.timer Client.timer_after_expiry Client.retry_timer
  rw [hl, hc]; dsimp only
  rw [hp]; dsimp only
  rw [reached_spec, hnext]
  have hle : t ≤ self.now := (UScalar.le_equiv _ _).2 hdue
  simp [hle]

/-- `Client.broadcast_tried` outside REQUESTING: the exchange has broadcast once it fell back
from the known server, or from its first message when no server is known (RFC 2131 §4.4.4). -/
theorem broadcast_tried_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (hp : self.phase ≠ Phase.Requesting) :
    Client.broadcast_tried asRef cl inst self =
      ok (self.known_tried || self.config.known_server.isNone) := by
  unfold Client.broadcast_tried
  cases hph : self.phase <;> cases hk : self.config.known_server <;> simp_all

/-- In `Informing` with no lease/candidate, at a retransmission moment (`next_at ≤ now`) when
`started_at + 60000 ≤ now` and the exchange has broadcast (RFC 2131 §4.4.3 "60 seconds or 4
tries", §4.4.4), `Client.timer` selects `Timer.GiveUp`. -/
theorem timer_inform_give_up_time_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT)
    (hp : self.phase = Phase.Informing) (hl : self.lease = none) (hc : self.candidate = none)
    (hst : self.started_at.val ≤ 2 ^ 62)
    (hdue : self.started_at.val + 60000 ≤ self.now.val)
    (t : U64) (hnext : self.next_at = some t) (hmoment : t.val ≤ self.now.val)
    (hbcast : self.known_tried = true ∨ self.config.known_server = none) :
    Client.timer asRef cl inst self = ok (some Timer.GiveUp) := by
  unfold Client.timer Client.timer_after_expiry Client.retry_timer
  rw [hl, hc]; dsimp only
  rw [hp]; dsimp only
  rw [reached_spec, hnext]
  have hle : t ≤ self.now := (UScalar.le_equiv _ _).2 hmoment
  obtain ⟨lim, hlim, hlimv⟩ := Library.ok_of_spec
    (U64.add_spec (x := self.started_at) (y := 60000#u64) (by scalar_tac))
  have h60k : (60000#u64).val = 60000 := rfl
  have hle2 : lim.val ≤ self.now.val := by omega
  rcases hbcast with h | h
  · simp [hle, hlim, hle2, h, broadcast_tried_spec asRef cl inst]
  · simp [hle, hlim, hle2, h, broadcast_tried_spec asRef cl inst]

/-- When no timer is due (`Client.timer = ok none`), `Client.fire` returns `ok (false, self)`. -/
theorem fire_none {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (ht : Client.timer asRef cl inst self = ok none) :
    Client.fire asRef cl inst EInst self entropy = ok (false, self) := by
  unfold Client.fire
  rw [ht, bind_ok]

private theorem u8_3_sub_1 : 3#u8 - 1#u8 = ok 2#u8 := by
  obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (U8.sub_spec (x := 3#u8) (y := 1#u8) (by decide))
  rw [hz]; congr 1; apply UScalar.eq_of_val_eq; simpa using hzv

/-- When no timer is due, `Client.pump` leaves `self` unchanged. -/
theorem pump_idle {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (ht : Client.timer asRef cl inst self = ok none) :
    Client.pump asRef cl inst EInst self entropy = ok self := by
  unfold Client.pump
  conv_lhs => unfold Client.pump_loop
  have hgt : (3#u8 : U8) > 0#u8 := by decide
  simp only [hgt, ↓reduceIte, fire_none asRef cl inst EInst self entropy ht, bind_ok, uncurry, Bool.false_eq_true]
  conv_lhs => unfold Client.pump_loop
  have hngt : ¬ ((0#u8 : U8) > 0#u8) := by decide
  simp only [hngt, ↓reduceIte]

/-- When `Client.fire` runs once from `self` to `self1` and `self1` has no due timer,
`Client.pump` finishes in one round and returns `ok self1`. -/
theorem pump_one {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self self1 : Client B M V D W S OFFERS OUT) (entropy : E)
    (hf : Client.fire asRef cl inst EInst self entropy = ok (true, self1))
    (ht1 : Client.timer asRef cl inst self1 = ok none) :
    Client.pump asRef cl inst EInst self entropy = ok self1 := by
  unfold Client.pump
  conv_lhs => unfold Client.pump_loop
  have h3 : (3#u8 : U8) > 0#u8 := by decide
  simp only [h3, ↓reduceIte, hf, bind_ok, uncurry, u8_3_sub_1]
  conv_lhs => unfold Client.pump_loop
  have h2 : (2#u8 : U8) > 0#u8 := by decide
  simp only [h2, ↓reduceIte, fire_none asRef cl inst EInst self1 entropy ht1, bind_ok, uncurry, Bool.false_eq_true]
  conv_lhs => unfold Client.pump_loop
  have h0 : ¬ ((0#u8 : U8) > 0#u8) := by decide
  simp only [h0, ↓reduceIte]

/-- After `Client.restart` with `delay ≥ 0`, `Client.timer` is `none` because `next_at > now`. -/
theorem timer_none_after_init {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (t : U64)
    (hp : self.phase = Phase.Init) (hl : self.lease = none) (hc : self.candidate = none)
    (hnext : self.next_at = some t) (hgt : self.now.val < t.val) :
    Client.timer asRef cl inst self = ok none := by
  unfold Client.timer Client.timer_after_expiry
  rw [hl, hc]; dsimp only
  rw [hp]; dsimp only
  rw [reached_spec, hnext]
  have hnle : ¬ (t ≤ self.now) := fun h => by have := (UScalar.le_equiv _ _).1 h; omega
  simp [hnle]

/-! ## Concrete state-machine step refinements (`Client.fire`, `Client.tick`) -/

/-- `Client.fire` on an expired lease transitions to `Init`, clears `lease`/`candidate`/`chosen`,
emits `Notice.StopAddress`, preserves `ClientRefines`, and witnesses `Dhcp.ClientStep.expire`. -/
theorem fire_expire_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (l : Lease B) (exp : U64) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val)
    (hl : self.lease = some l) (hexp : l.expires = some exp)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (hdue : exp.val ≤ self.now.val)
    (x : U64) (hb : EInst.bounded entropy self.entropy_index 9000#u64 = ok x)
    (s : Dhcp.ClientState)
    (href : ClientRefines inst self s)
    (huse : s.phase = .bound ∨ s.phase = .renewing ∨ s.phase = .rebinding) :
    ∃ self' q' t s',
      Client.fire asRef cl inst EInst self entropy = ok (true, self') ∧
      ClientRefines inst self' s' ∧
      self'.now = self.now ∧
      self'.phase = Phase.Init ∧
      self'.lease = none ∧
      self'.candidate = none ∧
      self'.chosen = none ∧
      self'.next_at = some t ∧
      self.now.val + 1000 ≤ t.val ∧
      t.val ≤ self.now.val + 10000 ∧
      self'.outputs = q' ∧
      QueueProofs.Holds q' (xs ++ [.Notice (.StopAddress l.configuration.address)]) ∧
      Client.timer asRef cl inst self' = ok none ∧
      Dhcp.ClientStep s (.expire self.now.val) s' [] := by
  have ht := timer_expire_priority asRef cl inst self l exp hl hexp hdue
  have hself : { self with lease := some l } = self := by cases self; cases hl; rfl
  unfold Client.fire
  simp only [ht, bind_ok, uncurry, hl, hself]
  unfold Client.expire
  obtain ⟨q', hnot, hq'⟩ := notice_spec asRef cl inst
    ({ self with previous_address := some l.configuration.address }) xs hq
    (.StopAddress l.configuration.address) hroom
  rw [hnot, bind_ok]
  obtain ⟨t, ei', a, hres, -, hlo, hhi⟩ := restart_spec asRef cl inst EInst
    ({ self with previous_address := some l.configuration.address, outputs := q' })
    entropy 0#u64 hn he (by decide) x hb
  rw [hres, bind_ok]
  dsimp only at hlo hhi
  have hltFalse : Dhcp.ltT (some self.now.val) (leaseOf l).expiry = false := by
    simp only [leaseOf, hexp, Option.map_some, Dhcp.ltT]
    have : ¬ (self.now.val < exp.val) := by omega
    simp [this]
  have hslease : s.lease = some (leaseOf l) := by
    rw [href.2.2.2.2.2.1, hl]; rfl
  have h0 : (0#u64).val = 0 := rfl
  let s' : Dhcp.ClientState :=
    { s with phase := .init, lease := none, remembered := none, chosen := none }
  have hstep : Dhcp.ClientStep s (.expire self.now.val) s' [] :=
    Dhcp.ClientStep.expire s (leaseOf l) self.now.val huse hslease hltFalse
  refine ⟨_, q', t, s', rfl,
    ⟨rfl, href.2.1, href.2.2.1, href.2.2.2.1, href.2.2.2.2.1, rfl, fun h => by cases h⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, by omega, by omega,
    rfl, hq', ?_, hstep⟩
  · exact timer_none_after_init asRef cl inst _ t rfl rfl rfl rfl (by dsimp only; omega)

/-- `Client.tick` on an expiring lease immediately fires `Expire`, drops the lease,
moves to `Phase.Init`, emits `Notice.StopAddress`, preserves `ClientRefines`, and
witnesses `Dhcp.ClientStep.expire` (RFC 2131 §3.7, §4.4.5). -/
theorem tick_expire_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E) (elapsed : U64)
    (l : Lease B) (exp : U64) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val)
    (hl : self.lease = some l) (hexp : l.expires = some exp)
    (hn : self.now.val + elapsed.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (htries : self.tries.val ≤ 2 ^ 62)
    (hdue : exp.val ≤ self.now.val + elapsed.val)
    (x : U64) (hb : EInst.bounded entropy self.entropy_index 9000#u64 = ok x)
    (s : Dhcp.ClientState)
    (href : ClientRefines inst self s)
    (huse : s.phase = .bound ∨ s.phase = .renewing ∨ s.phase = .rebinding) :
    ∃ self' q' s',
      Client.tick asRef cl inst EInst self entropy elapsed = ok (true, self') ∧
      ClientRefines inst self' s' ∧
      self'.phase = Phase.Init ∧
      self'.lease = none ∧
      self'.now.val = self.now.val + elapsed.val ∧
      self'.outputs = q' ∧
      QueueProofs.Holds q' (xs ++ [.Notice (.StopAddress l.configuration.address)]) ∧
      Dhcp.ClientStep s (.expire self'.now.val) s' [] := by
  unfold Client.tick
  rw [within_true asRef cl inst self (by omega) he htries, bind_ok, limit_eq, bind_ok]
  obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
    (U64.sub_spec (x := 4611686018427387904#u64) (y := self.now) (by rw [limit_val]; omega))
  rw [hrem, bind_ok]
  have hngt : ¬ (elapsed > rem) := fun h => by
    have := (UScalar.lt_equiv _ _).1 h; rw [limit_val] at hremv; omega
  simp only [hngt, ↓reduceIte]
  obtain ⟨now1, hnow1, hnow1v⟩ := Library.ok_of_spec
    (U64.add_spec (x := self.now) (y := elapsed) (by scalar_tac))
  rw [hnow1, bind_ok]
  obtain ⟨self', q', t, s', hfire, href', hnow', hp', hl', -, -, -, -, -, ho', hq', ht', hstep⟩ :=
    fire_expire_spec asRef cl inst EInst { self with now := now1 } entropy l exp xs hq hroom hl hexp
      (by rw [hnow1v]; omega) he (by rw [hnow1v]; omega) x hb s href huse
  have hpump := pump_one asRef cl inst EInst { self with now := now1 } self' entropy hfire ht'
  rw [hpump, bind_ok]
  exact ⟨self', q', s', rfl, href', hp', hl', by rw [hnow', hnow1v], ho', hq',
    by rw [hnow']; exact hstep⟩

/-- `Client.select_xid` selects an 'xid' (RFC 2131 §4.1): the entropy word, or, when
identifiers are sequential and the client selected one since it started, the next after
that one. It records the 'xid' as the last selected and advances the entropy index. -/
theorem select_xid_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (he : self.entropy_index.val ≤ 2 ^ 62)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w) :
    ∃ xid ei',
      Client.select_xid asRef cl inst EInst self entropy =
        ok (xid, { self with last_xid := some xid, entropy_index := ei' }) ∧
      ei'.val = self.entropy_index.val + 1 ∧
      (xid = w ∨
        (self.config.transaction_identifiers = .Sequential ∧
          ∃ prev, self.last_xid = some prev ∧ xid = U32.wrapping_add prev 1#u32)) := by
  unfold Client.select_xid
  rw [DhcpEngineSend.transaction_sequence_spec, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
    (U64.add_spec (x := self.entropy_index) (y := 1#u64) (by scalar_tac))
  have h1 : (1#u64).val = 1 := rfl
  cases hpol : self.config.transaction_identifiers with
  | Random | Reuse =>
    simp only [bind_ok, uncurry, hw, hi1]
    exact ⟨w, i1, rfl, by omega, Or.inl rfl⟩
  | Sequential =>
    cases hlast : self.last_xid with
    | none =>
      simp only [hw, bind_ok, uncurry, hi1]
      exact ⟨w, i1, rfl, by omega, Or.inl rfl⟩
    | some prev =>
      have hlift : lift (core.num.U32.wrapping_add prev 1#u32) = ok (U32.wrapping_add prev 1#u32) := rfl
      simp only [hlift, bind_ok, uncurry, hi1]
      exact ⟨U32.wrapping_add prev 1#u32, i1, rfl, by omega, Or.inr ⟨trivial, prev, rfl, rfl⟩⟩

/-- `Client.new_transaction` picks a fresh `xid`, records `request_at := now`, `tries := 1`. -/
theorem new_transaction_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (he : self.entropy_index.val ≤ 2 ^ 62)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w) :
    ∃ xid ei',
      Client.new_transaction asRef cl inst EInst self entropy =
        ok { self with
          xid := xid,
          last_xid := some xid,
          entropy_index := ei',
          tries := 1#u64,
          request_at := self.now } ∧
      ei'.val = self.entropy_index.val + 1 ∧
      (xid = w ∨
        (self.config.transaction_identifiers = .Sequential ∧
          ∃ prev, self.last_xid = some prev ∧ xid = U32.wrapping_add prev 1#u32)) := by
  obtain ⟨xid, ei', hsel, hei, hx⟩ := select_xid_spec asRef cl inst EInst self entropy he w hw
  refine ⟨xid, ei', ?_, hei, hx⟩
  unfold Client.new_transaction
  rw [hsel]
  simp only [bind_ok, uncurry_apply_pair]

/-- `Client.schedule_renewal` computes `next_at` when `target = some tg`. -/
theorem schedule_renewal_some_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (tg : U64)
    (hn : self.now.val ≤ 2 ^ 62) (htg : tg.val ≤ self.now.val + 2 ^ 61) :
    ∃ t, Client.schedule_renewal asRef cl inst self (some tg) = ok { self with next_at := some t } ∧
      t.val = self.now.val + max ((tg.val - self.now.val) / 2) 60000 := by
  unfold Client.schedule_renewal
  dsimp only
  have h60k : (60000#u64).val = 60000 := rfl
  have h2 : (2#u64).val = 2 := rfl
  by_cases hge : tg ≥ self.now
  · have hgev : self.now.val ≤ tg.val := (UScalar.le_equiv _ _).1 hge
    simp only [hge, ↓reduceIte]
    obtain ⟨diff, hdiff, hdiffv⟩ := Library.ok_of_spec (U64.sub_spec (x := tg) (y := self.now) hgev)
    rw [hdiff, bind_ok]
    obtain ⟨half, hhalf, hhalfv⟩ := Library.ok_of_spec (U64.div_spec (x := diff) (y := 2#u64) (by decide))
    rw [hhalf, bind_ok]
    have hhalf_eq : half.val = (tg.val - self.now.val) / 2 := by rw [hhalfv, hdiffv.1, h2]
    have hhalf_bd : half.val ≤ 2 ^ 61 := by omega
    by_cases h60 : half ≥ 60000#u64
    · have h60v : 60000 ≤ half.val := (UScalar.le_equiv _ _).1 h60
      simp only [h60, ↓reduceIte, bind_ok]
      obtain ⟨t, ht, htv⟩ := Library.ok_of_spec (U64.add_spec (x := self.now) (y := half) (by scalar_tac))
      rw [ht, bind_ok]
      exact ⟨t, rfl, by omega⟩
    · have h60v : half.val < 60000 := by
        have : ¬ (60000 ≤ half.val) := fun h => h60 ((UScalar.le_equiv _ _).2 h)
        omega
      simp only [h60, ↓reduceIte, bind_ok]
      obtain ⟨t, ht, htv⟩ := Library.ok_of_spec (U64.add_spec (x := self.now) (y := 60000#u64) (by scalar_tac))
      rw [ht, bind_ok]
      exact ⟨t, rfl, by omega⟩
  · have hlt : tg.val < self.now.val := by
      have : ¬ (self.now.val ≤ tg.val) := fun h => hge ((UScalar.le_equiv _ _).2 h)
      omega
    simp only [hge, ↓reduceIte, bind_ok]
    have hn60 : ¬ ((0#u64 : U64) ≥ 60000#u64) := by decide
    simp only [hn60, ↓reduceIte, bind_ok]
    obtain ⟨t, ht, htv⟩ := Library.ok_of_spec (U64.add_spec (x := self.now) (y := 60000#u64) (by scalar_tac))
    rw [ht, bind_ok]
    exact ⟨t, rfl, by omega⟩

theorem schedule_renewal_none_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    Client.schedule_renewal asRef cl inst self none = ok { self with next_at := none } := by
  unfold Client.schedule_renewal; rfl

theorem elapsed_ok {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    ∃ s, Client.elapsed asRef cl inst self = ok s := by
  unfold Client.elapsed
  by_cases hge : self.now ≥ self.started_at
  · have hgev : self.started_at.val ≤ self.now.val := (UScalar.le_equiv _ _).1 hge
    simp only [hge, ↓reduceIte]
    obtain ⟨since, hsince, -⟩ := Library.ok_of_spec (U64.sub_spec (x := self.now) (y := self.started_at) hgev)
    rw [hsince, bind_ok]
    obtain ⟨secs, hsecs, -⟩ := Library.ok_of_spec (U64.div_spec (x := since) (y := 1000#u64) (by decide))
    rw [hsecs, bind_ok]
    split <;> exact ⟨_, rfl⟩
  · simp only [hge, ↓reduceIte, bind_ok]
    obtain ⟨secs, hsecs, -⟩ := Library.ok_of_spec (U64.div_spec (x := 0#u64) (y := 1000#u64) (by decide))
    rw [hsecs, bind_ok]
    split <;> exact ⟨_, rfl⟩

theorem message_ok {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (kind : Kind) :
    ∃ send, Client.message asRef cl inst self kind = ok send := by
  unfold Client.message
  by_cases ht : self.known_tried
  · simp only [ht, ↓reduceIte, bind_ok, uncurry]
    obtain ⟨el', hel'⟩ := elapsed_ok asRef cl inst _
    rw [hel', bind_ok]
    cases kind with
    | Discover | Reboot _ | Renew _ _ | Rebind _ | Decline _ _ | Release _ _ =>
      simp only [bind_ok, uncurry]; exact ⟨_, rfl⟩
    | Select _ _ _ =>
      by_cases h1 : self.tries = 1#u64 <;> by_cases h2 : self.tries > 1#u64 <;> simp [h1, h2]
    | Inform _ =>
      by_cases hd : self.discover_sent <;> simp [hd]
  · cases hk : self.config.known_server with
    | none =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry]
      obtain ⟨el', hel'⟩ := elapsed_ok asRef cl inst _
      rw [hel', bind_ok]
      cases kind with
      | Discover | Reboot _ | Renew _ _ | Rebind _ | Decline _ _ | Release _ _ =>
        simp only [bind_ok, uncurry]; exact ⟨_, rfl⟩
      | Select _ _ _ =>
        by_cases h1 : self.tries = 1#u64 <;> by_cases h2 : self.tries > 1#u64 <;> simp [h1, h2]
      | Inform _ =>
        by_cases hd : self.discover_sent <;> simp [hd]
    | some s =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry]
      obtain ⟨el', hel'⟩ := elapsed_ok asRef cl inst _
      rw [hel', bind_ok]
      cases kind with
      | Discover | Reboot _ | Renew _ _ | Rebind _ | Decline _ _ | Release _ _ =>
        simp only [bind_ok, uncurry]; exact ⟨_, rfl⟩
      | Select _ _ _ =>
        by_cases h1 : self.tries = 1#u64 <;> by_cases h2 : self.tries > 1#u64 <;> simp [h1, h2]
      | Inform _ =>
        by_cases hd : self.discover_sent <;> simp [hd]

theorem emit_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (kind : Kind) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val) :
    ∃ send q', Client.message asRef cl inst self kind = ok send ∧
      Client.emit asRef cl inst self kind =
        ok { self with
          discover_sent := match kind with | .Discover => true | _ => self.discover_sent,
          outputs := q' } ∧
      QueueProofs.Holds q' (xs ++ [.Send send]) := by
  obtain ⟨send, hsend⟩ := message_ok asRef cl inst self kind
  cases kind with
  | Discover =>
    obtain ⟨q', hp, hq'⟩ := push_spec asRef cl inst ({ self with discover_sent := true }) xs hq (.Send send) hroom
    refine ⟨send, q', hsend, ?_, hq'⟩
    unfold Client.emit
    rw [hsend, bind_ok]; dsimp only; rw [bind_ok]; exact hp
  | Select _ _ _ | Reboot _ | Renew _ _ | Rebind _ | Inform _ | Decline _ _ | Release _ _ =>
    obtain ⟨q', hp, hq'⟩ := push_spec asRef cl inst self xs hq (.Send send) hroom
    refine ⟨send, q', hsend, ?_, hq'⟩
    unfold Client.emit
    rw [hsend, bind_ok]; dsimp only; rw [bind_ok]; exact hp

/-- `Client.emit_selected` queues the message of `kind` with the 'xid' the client selected
for it (RFC 2131 Table 5: DHCPDECLINE and DHCPRELEASE). -/
theorem emit_selected_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (kind : Kind) (xid : U32) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val) :
    ∃ send q', Client.message asRef cl inst self kind = ok send ∧
      Client.emit_selected asRef cl inst self kind xid = ok { self with outputs := q' } ∧
      QueueProofs.Holds q' (xs ++ [.Send { send with xid := xid }]) := by
  obtain ⟨send, hsend⟩ := message_ok asRef cl inst self kind
  obtain ⟨q', hp, hq'⟩ := push_spec asRef cl inst self xs hq (.Send { send with xid := xid }) hroom
  refine ⟨send, q', hsend, ?_, hq'⟩
  unfold Client.emit_selected
  rw [hsend, bind_ok]
  exact hp

/-- The client MUSTs of Table 5 other than the DHCPREQUEST of SELECTING do not constrain the
'xid': a message that meets them still does with another 'xid'. -/
theorem client_send_must_xid {htype : UInt8} {hw : Dhcp.Bytes} {s : Dhcp.ClientSend}
    {m : Dhcp.Message} (x : UInt32) (hs : ∀ o secs d r, s ≠ .requestSelecting o secs d r)
    (h : Dhcp.ClientSendMust htype hw s m) :
    Dhcp.ClientSendMust htype hw s { m with xid := x } := by
  cases s <;> first
    | exact absurd rfl (hs _ _ _ _)
    | (unfold Dhcp.ClientSendMust at h ⊢; exact h)

/-- `Client.begin_renewal` (for both T1 renewal and T2 rebinding) transitions to
`Renewing`/`Rebinding`, emits `Kind.Renew`/`Kind.Rebind` via `Client.message`, and
schedules the next renewal retry. -/
theorem begin_renewal_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E) (rebinding : Bool)
    (l : Lease B) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val)
    (hl : self.lease = some l)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (ht2b : ∀ t, l.t2 = some t → t.val ≤ self.now.val + 2 ^ 61)
    (hexpb : ∀ t, l.expires = some t → t.val ≤ self.now.val + 2 ^ 61)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w) :
    ∃ self' send q' xid, ∃ selfMsg : Client B M V D W S OFFERS OUT,
      Client.begin_renewal asRef cl inst EInst self entropy rebinding = ok self' ∧
      self'.phase = (if rebinding then Phase.Rebinding else Phase.Renewing) ∧
      self'.config = self.config ∧
      self'.arenas = self.arenas ∧
      self'.xid = xid ∧
      self'.request_at = self.now ∧
      self'.lease = some l ∧
      self'.outputs = q' ∧
      QueueProofs.Holds q' (xs ++ [.Send send]) ∧
      selfMsg.config = self.config ∧
      selfMsg.arenas = self.arenas ∧
      selfMsg.xid = xid ∧
      Client.message asRef cl inst selfMsg
        (if rebinding then Kind.Rebind l.configuration.address
         else Kind.Renew l.configuration.address l.server) = ok send ∧
      send.xid = xid ∧
      send.kind = SendType.Request ∧
      send.ciaddr = l.configuration.address ∧
      send.server_id = none ∧
      send.requested_ip = none ∧
      send.destination = (if rebinding then BROADCAST else l.server) ∧
      send.source = l.configuration.address := by
  unfold Client.begin_renewal
  simp only [hl, bind_ok, uncurry]
  suffices hbody : ∀ ks : Bool,
      ∃ self' send q' xid, ∃ selfMsg : Client B M V D W S OFFERS OUT,
        (do
          let i ← if ks then ok self.started_at else ok self.now
          let p ← if rebinding then ok Phase.Rebinding else ok Phase.Renewing
          let self1 ← Client.new_transaction asRef cl inst EInst
            { self with phase := p, started_at := i, lease := some l } entropy
          if rebinding then
            let self2 ← Client.emit asRef cl inst self1 (Kind.Rebind l.configuration.address)
            Client.schedule_renewal asRef cl inst self2 l.expires
          else
            let self2 ← Client.emit asRef cl inst self1 (Kind.Renew l.configuration.address l.server)
            Client.schedule_renewal asRef cl inst self2 l.t2) = ok self' ∧
        self'.phase = (if rebinding then Phase.Rebinding else Phase.Renewing) ∧
        self'.config = self.config ∧
        self'.arenas = self.arenas ∧
        self'.xid = xid ∧
        self'.request_at = self.now ∧
        self'.lease = some l ∧
        self'.outputs = q' ∧
        QueueProofs.Holds q' (xs ++ [.Send send]) ∧
        selfMsg.config = self.config ∧
        selfMsg.arenas = self.arenas ∧
        selfMsg.xid = xid ∧
        Client.message asRef cl inst selfMsg
          (if rebinding then Kind.Rebind l.configuration.address
           else Kind.Renew l.configuration.address l.server) = ok send ∧
        send.xid = xid ∧
        send.kind = SendType.Request ∧
        send.ciaddr = l.configuration.address ∧
        send.server_id = none ∧
        send.requested_ip = none ∧
        send.destination = (if rebinding then BROADCAST else l.server) ∧
        send.source = l.configuration.address by
    cases self.phase <;> simp only [bind_ok] <;> exact hbody _
  intro ks
  set st := if ks then self.started_at else self.now
  set ph := if rebinding then Phase.Rebinding else Phase.Renewing
  have hst : (if ks then ok self.started_at else ok self.now) = ok st := by
    cases ks <;> rfl
  have hph : (if rebinding then ok Phase.Rebinding else ok Phase.Renewing) = ok ph := by
    cases rebinding <;> rfl
  rw [hst, bind_ok, hph, bind_ok]
  obtain ⟨xid, ei', hnt, -, -⟩ := new_transaction_spec asRef cl inst EInst
    { self with phase := ph, started_at := st, lease := some l } entropy he w hw
  rw [hnt, bind_ok]
  let self1 : Client B M V D W S OFFERS OUT := {
    self with
      phase := ph, started_at := st, lease := some l,
      xid := xid, last_xid := some xid, entropy_index := ei',
      tries := 1#u64, request_at := self.now }
  cases rebinding with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨send, q', hmsg, hemit, hq'⟩ := emit_spec asRef cl inst self1 (Kind.Renew l.configuration.address l.server) xs hq hroom
    rw [hemit, bind_ok]
    have hfields : send.xid = xid ∧ send.kind = SendType.Request ∧ send.ciaddr = l.configuration.address ∧
        send.server_id = none ∧ send.requested_ip = none ∧ send.destination = l.server ∧
        send.source = l.configuration.address := by
      unfold Client.message at hmsg
      dsimp only [self1] at hmsg
      by_cases ht : self.known_tried
      · simp only [ht, ↓reduceIte, bind_ok, uncurry] at hmsg
        obtain ⟨el, hel⟩ := elapsed_ok asRef cl inst _
        rw [hel, bind_ok, Result.ok.injEq] at hmsg
        rw [← hmsg]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases hk : self.config.known_server <;> (
          simp only [ht, hk, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry] at hmsg
          obtain ⟨el, hel⟩ := elapsed_ok asRef cl inst _
          rw [hel, bind_ok, Result.ok.injEq] at hmsg
          rw [← hmsg]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    cases ht2 : l.t2 with
    | none =>
      rw [schedule_renewal_none_spec]
      exact ⟨_, send, q', xid, self1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hq', rfl, rfl, rfl,
        hmsg, hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1, hfields.2.2.2.2.1,
        hfields.2.2.2.2.2.1, hfields.2.2.2.2.2.2⟩
    | some tg =>
      obtain ⟨t, hsr, -⟩ := schedule_renewal_some_spec asRef cl inst { self1 with outputs := q' } tg hn (ht2b tg ht2)
      rw [hsr]
      exact ⟨_, send, q', xid, self1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hq', rfl, rfl, rfl,
        hmsg, hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1, hfields.2.2.2.2.1,
        hfields.2.2.2.2.2.1, hfields.2.2.2.2.2.2⟩
  | true =>
    simp only [↓reduceIte]
    obtain ⟨send, q', hmsg, hemit, hq'⟩ := emit_spec asRef cl inst self1 (Kind.Rebind l.configuration.address) xs hq hroom
    rw [hemit, bind_ok]
    have hfields : send.xid = xid ∧ send.kind = SendType.Request ∧ send.ciaddr = l.configuration.address ∧
        send.server_id = none ∧ send.requested_ip = none ∧ send.destination = BROADCAST ∧
        send.source = l.configuration.address := by
      unfold Client.message at hmsg
      dsimp only [self1] at hmsg
      by_cases ht : self.known_tried
      · simp only [ht, ↓reduceIte, bind_ok, uncurry] at hmsg
        obtain ⟨el, hel⟩ := elapsed_ok asRef cl inst _
        rw [hel, bind_ok, Result.ok.injEq] at hmsg
        rw [← hmsg]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases hk : self.config.known_server <;> (
          simp only [ht, hk, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry] at hmsg
          obtain ⟨el, hel⟩ := elapsed_ok asRef cl inst _
          rw [hel, bind_ok, Result.ok.injEq] at hmsg
          rw [← hmsg]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    cases hex : l.expires with
    | none =>
      rw [schedule_renewal_none_spec]
      exact ⟨_, send, q', xid, self1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hq', rfl, rfl, rfl,
        hmsg, hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1, hfields.2.2.2.2.1,
        hfields.2.2.2.2.2.1, hfields.2.2.2.2.2.2⟩
    | some tg =>
      obtain ⟨t, hsr, -⟩ := schedule_renewal_some_spec asRef cl inst { self1 with outputs := q' } tg hn (hexpb tg hex)
      rw [hsr]
      exact ⟨_, send, q', xid, self1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hq', rfl, rfl, rfl,
        hmsg, hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1, hfields.2.2.2.2.1,
        hfields.2.2.2.2.2.1, hfields.2.2.2.2.2.2⟩

/-- `Client.fire` in `Bound` at T1 (before T2 and expiry) transitions to `Renewing`,
unicasts a `DHCPREQUEST` to `l.server`, preserves `ClientRefines`, and satisfies
`Dhcp.ClientStep.renew`, `Dhcp.ClientTimersMust`, `Dhcp.ClientSendMust`, and
`Dhcp.ClientDestOk` on the engine's actual emitted `send`. -/
theorem fire_renew_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (l : Lease B) (t1 : U64) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val)
    (hp : self.phase = Phase.Bound) (hl : self.lease = some l) (hc : self.candidate = none)
    (vals : Slice U8)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (ofU32 a) = true)
    (hsrv : l.server ≠ BROADCAST)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (hnotexp : Dhcp.ltT (some self.now.val) (l.expires.map (·.val)) = true)
    (ht1 : l.t1 = some t1) (hdue : t1.val ≤ self.now.val)
    (ht2b : ∀ t, l.t2 = some t → t.val ≤ self.now.val + 2 ^ 61)
    (hexpb : ∀ t, l.expires = some t → t.val ≤ self.now.val + 2 ^ 61)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w)
    (s : Dhcp.ClientState) (href : ClientRefines inst self s) :
    ∃ self' send q' s',
      Client.fire asRef cl inst EInst self entropy = ok (true, self') ∧
      ClientRefines inst self' s' ∧
      self'.phase = Phase.Renewing ∧
      self'.outputs = q' ∧
      QueueProofs.Holds q' (xs ++ [.Send send]) ∧
      send.destination = l.server ∧
      send.ciaddr = l.configuration.address ∧
      Dhcp.ClientStep s (.timeT1 self.now.val) s'
        [(.requestRenewing (leaseOf l).addr (leaseOf l).server,
          DhcpEngineSend.sendToMessage self.config vals.val send)] ∧
      Dhcp.ClientTimersMust s (.timeT1 self.now.val) s' ∧
      Dhcp.ClientSendMust (ofU8 self.config.htype) (ofBytes (DhcpEngineSend.hwOf self.config))
        (.requestRenewing (leaseOf l).addr (leaseOf l).server)
        (DhcpEngineSend.sendToMessage self.config vals.val send) ∧
      Dhcp.ClientDestOk (.requestRenewing (leaseOf l).addr (leaseOf l).server)
        (self.config.known_server.map ofU32)
        (DhcpEngineSend.sendToDest send) := by
  have ht := timer_renew_spec asRef cl inst self l t1 hp hl hc hnotexp ht1 hdue
  have hself : { self with lease := some l } = self := by cases self; cases hl; rfl
  unfold Client.fire
  simp only [ht, bind_ok, uncurry, hl, hself]
  obtain ⟨self', send, q', xid, selfMsg, hbr, hp', hcfg', hprl', hx', -, hl', ho', hq',
      hcfgM, hprlM, -, hmsg, hsxid, -, hci, -, -, hdst, -⟩ :=
    begin_renewal_spec asRef cl inst EInst self entropy false l xs hq hroom
      hl hn he ht2b hexpb w hw
  rw [hbr, bind_ok]
  have hsph : s.phase = .bound := by rw [href.1, hp]; rfl
  have hslease : s.lease = some (leaseOf l) := by rw [href.2.2.2.2.2.1, hl]; rfl
  let m : Dhcp.Message := DhcpEngineSend.sendToMessage self.config vals.val send
  let s' : Dhcp.ClientState :=
    { s with phase := .renewing, xid := m.xid, sentAt := self.now.val,
             processStartedAt := self.now.val }
  have hmust := DhcpEngineSend.message_client_send_must asRef cl inst selfMsg
    (.Renew l.configuration.address l.server) m send vals.val
    (fun _ _ _ hc => by cases hc) hmsg
  rw [hcfgM] at hmust
  have hdest := DhcpEngineSend.message_client_dest_ok asRef cl inst selfMsg
    (.Renew l.configuration.address l.server) m send
    (by rw [hcfgM]; exact hknown)
    (fun _ _ h => by rcases h with h | h <;> cases h; exact hsrv) hmsg
  rw [hcfgM] at hdest
  have href' : ClientRefines inst self' s' := by
    refine ⟨by rw [hp']; rfl, by rw [hcfg']; exact href.2.1, by rw [hcfg']; exact href.2.2.1,
      by rw [hcfg', hprl']; exact href.2.2.2.1, ?_, by rw [hl']; exact hslease, fun h => by rw [hp'] at h; cases h⟩
    change m.xid = ofU32 self'.xid
    rw [hx', ← hsxid]; rfl
  refine ⟨self', send, q', s', rfl, href', hp', ho', hq', hdst, hci,
    Dhcp.ClientStep.renew s (leaseOf l) self.now.val m hsph hslease, ?_, hmust, hdest⟩
  constructor
  · intro _ _ _ _ _ _ _ h; cases h
  · intro _ _ h _ _ _ _; rw [hsph] at h; cases h

/-- `Client.fire` in `Renewing` at T2 (before expiry) transitions to `Rebinding`,
broadcasts a `DHCPREQUEST` to `BROADCAST`, preserves `ClientRefines`, and satisfies
`Dhcp.ClientStep.rebind`, `Dhcp.ClientTimersMust`, `Dhcp.ClientSendMust`, and
`Dhcp.ClientDestOk` on the engine's actual emitted `send`. -/
theorem fire_rebind_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (l : Lease B) (t2 : U64) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val)
    (hp : self.phase = Phase.Renewing) (hl : self.lease = some l) (hc : self.candidate = none)
    (vals : Slice U8)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (ofU32 a) = true)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (hnotexp : Dhcp.ltT (some self.now.val) (l.expires.map (·.val)) = true)
    (ht2 : l.t2 = some t2) (hdue : t2.val ≤ self.now.val)
    (ht2b : ∀ t, l.t2 = some t → t.val ≤ self.now.val + 2 ^ 61)
    (hexpb : ∀ t, l.expires = some t → t.val ≤ self.now.val + 2 ^ 61)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w)
    (s : Dhcp.ClientState) (href : ClientRefines inst self s) :
    ∃ self' send q' s',
      Client.fire asRef cl inst EInst self entropy = ok (true, self') ∧
      ClientRefines inst self' s' ∧
      self'.phase = Phase.Rebinding ∧
      self'.outputs = q' ∧
      QueueProofs.Holds q' (xs ++ [.Send send]) ∧
      send.destination = BROADCAST ∧
      send.ciaddr = l.configuration.address ∧
      Dhcp.ClientStep s (.timeT2 self.now.val) s'
        [(.requestRebinding (leaseOf l).addr,
          DhcpEngineSend.sendToMessage self.config vals.val send)] ∧
      Dhcp.ClientTimersMust s (.timeT2 self.now.val) s' ∧
      Dhcp.ClientSendMust (ofU8 self.config.htype) (ofBytes (DhcpEngineSend.hwOf self.config))
        (.requestRebinding (leaseOf l).addr)
        (DhcpEngineSend.sendToMessage self.config vals.val send) ∧
      Dhcp.ClientDestOk (.requestRebinding (leaseOf l).addr)
        (self.config.known_server.map ofU32)
        (DhcpEngineSend.sendToDest send) := by
  have ht := timer_rebind_spec asRef cl inst self l t2 hp hl hc hnotexp ht2 hdue
  have hself : { self with lease := some l } = self := by cases self; cases hl; rfl
  unfold Client.fire
  simp only [ht, bind_ok, uncurry, hl, hself]
  obtain ⟨self', send, q', xid, selfMsg, hbr, hp', hcfg', hprl', hx', -, hl', ho', hq',
      hcfgM, hprlM, -, hmsg, hsxid, -, hci, -, -, hdst, -⟩ :=
    begin_renewal_spec asRef cl inst EInst self entropy true l xs hq hroom
      hl hn he ht2b hexpb w hw
  rw [hbr, bind_ok]
  have hsph : s.phase = .renewing := by rw [href.1, hp]; rfl
  have hslease : s.lease = some (leaseOf l) := by rw [href.2.2.2.2.2.1, hl]; rfl
  let m : Dhcp.Message := DhcpEngineSend.sendToMessage self.config vals.val send
  let s' : Dhcp.ClientState :=
    { s with phase := .rebinding, xid := m.xid, sentAt := self.now.val }
  have hmust := DhcpEngineSend.message_client_send_must asRef cl inst selfMsg
    (.Rebind l.configuration.address) m send vals.val
    (fun _ _ _ hc => by cases hc) hmsg
  rw [hcfgM] at hmust
  have hdest := DhcpEngineSend.message_client_dest_ok asRef cl inst selfMsg
    (.Rebind l.configuration.address) m send
    (by rw [hcfgM]; exact hknown)
    (fun _ _ h => by rcases h with h | h <;> cases h) hmsg
  rw [hcfgM] at hdest
  have href' : ClientRefines inst self' s' := by
    refine ⟨by rw [hp']; rfl, by rw [hcfg']; exact href.2.1, by rw [hcfg']; exact href.2.2.1,
      by rw [hcfg', hprl']; exact href.2.2.2.1, ?_, by rw [hl']; exact hslease, fun h => by rw [hp'] at h; cases h⟩
    change m.xid = ofU32 self'.xid
    rw [hx', ← hsxid]; rfl
  refine ⟨self', send, q', s', rfl, href', hp', ho', hq', hdst, hci,
    Dhcp.ClientStep.rebind s (leaseOf l) self.now.val m hsph hslease
      ⟨t2.val, by simp [leaseOf, ht2], hdue⟩, ?_, hmust, hdest⟩
  constructor
  · intro _ _ h _ _ _ _; rw [hsph] at h; cases h
  · intro _ _ _ _ _ _ _ h; cases h

/-! ## Receive state-machine steps (`Client.input`, `Client.receive`) -/

/-- `Client.input` discards any message whose `xid` does not match `self.xid`
(RFC 2131 §4.4.1, §4.4.5, `ClientStep.discard` / `ClientStep.selectingDiscard`). -/
theorem input_wrong_xid_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (message : Received B) (hne : message.reading.header.xid ≠ self.xid) :
    Client.input asRef cl inst EInst self entropy message = ok self := by
  unfold Client.input
  simp [hne]

/-- `Client.input` in `Bound`, `Informed`, `Init`, `InitReboot`, or `Stopped`
leaves protocol state unchanged (only `index` and `scratch` may update) and
witnesses `Dhcp.ClientStep.discard` (RFC 2131 Figure 5). -/
theorem input_discard_phase_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (message : Received B) (sl : Slice U8)
    (hasRef : asRef.as_ref message.payload = ok sl)
    (hdec : dhcp.decode sl = ok (.Ok message.reading))
    (hlaw : ScratchLawful inst)
    (hscr : ∀ sc, inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref self.arenas.scratch = ok sc →
      sl.val.length ≤ sc.val.length)
    (hvlaw : ValuesLawful inst)
    (hp : self.phase = Phase.Bound ∨ self.phase = Phase.Informed ∨
          self.phase = Phase.Init ∨ self.phase = Phase.InitReboot ∨
          self.phase = Phase.Stopped)
    (s : Dhcp.ClientState) (hsp : s.phase = phaseOf self.phase)
    (rd : Dhcp.Reading) :
    ∃ idx' scratch',
      Client.input asRef cl inst EInst self entropy message =
        ok { self with index := idx', arenas := { self.arenas with scratch := scratch' } } ∧
      Dhcp.ClientStep s (.recv rd.msg false self.now.val) s [] := by
  have hstep : Dhcp.ClientStep s (.recv rd.msg false self.now.val) s [] := by
    apply Dhcp.ClientStep.discard
    rcases hp with h | h | h | h | h <;> rw [h] at hsp <;> simp [phaseOf] at hsp <;> simp [hsp]
  unfold Client.input
  by_cases hxid : message.reading.header.xid = self.xid
  · simp only [bne_iff_ne, ne_eq, hxid, not_true_eq_false, ↓reduceIte, hasRef, bind_ok]
    obtain ⟨-, -, -, h240, hmax⟩ := DhcpRfc.accepted sl message.reading hdec
    obtain ⟨idx', hbuild, -⟩ := DhcpIndex.build_spec self.index sl message.reading.overload h240 hmax
    rw [hbuild, bind_ok]
    obtain ⟨vals, -, hvals, -⟩ := hvlaw self.arenas.values
    obtain ⟨-, b, scratch', -, hid, -, -⟩ :=
      identified_spec asRef cl inst { self with index := idx' } message sl hasRef hdec self.index
        hbuild hlaw hscr vals hvals
    rw [hid, bind_ok]
    cases b with
    | false => exact ⟨idx', scratch', rfl, hstep⟩
    | true =>
      rcases hp with h | h | h | h | h <;>
        exact ⟨idx', scratch', by simp [h], hstep⟩
  · simp only [bne_iff_ne, ne_eq, hxid, not_false_eq_true, ↓reduceIte]
    exact ⟨self.index, self.arenas.scratch, rfl, hstep⟩

/-- `Client.input` on a matching `DHCPNAK` in `Requesting`, `Rebooting`, `Renewing`, or `Rebinding`
transitions to `Init`, clears `lease`/`chosen`/`remembered`/`offers`, sets `reboot_rejected`
in `Rebooting`, emits `StopAddress` if bound, and witnesses `Dhcp.ClientStep.nak` (RFC 2131 §3.1, §3.2, Figure 5). -/
theorem input_nak_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (message : Received B) (sl : Slice U8) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val)
    (hasRef : asRef.as_ref message.payload = ok sl)
    (hdec : dhcp.decode sl = ok (.Ok message.reading))
    (hlaw : ScratchLawful inst)
    (hscr : ∀ sc, inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref self.arenas.scratch = ok sc →
      sl.val.length ≤ sc.val.length)
    (hvlaw : ValuesLawful inst)
    (hp : self.phase = Phase.Requesting ∨ self.phase = Phase.Rebooting ∨
          self.phase = Phase.Renewing ∨ self.phase = Phase.Rebinding)
    (hkind : message.reading.kind = dhcp.MessageType.Nak)
    (hxid : message.reading.header.xid = self.xid)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (hnb : self.nak_backoff_ms.val ≤ 2 ^ 62)
    (x : U64) (hb : EInst.bounded entropy self.entropy_index 9000#u64 = ok x)
    (s : Dhcp.ClientState)
    (href : ClientRefines inst self s)
    (hmatchIn : ∀ rd : Dhcp.Reading, Dhcp.decode (ofBytes sl.val) = .ok rd → s.matches rd.msg) :
    ∃ rd self' t s',
      Dhcp.decode (ofBytes sl.val) = .ok rd ∧
      Client.input asRef cl inst EInst self entropy message = ok self' ∧
      ClientRefines inst self' s' ∧
      self'.phase = Phase.Init ∧
      self'.lease = none ∧
      self'.chosen = none ∧
      self'.remembered = none ∧
      self'.next_at = some t ∧
      self.now.val + 1000 ≤ t.val ∧
      Client.timer asRef cl inst self' = ok none ∧
      (self.phase = Phase.Rebooting → self'.reboot_rejected = true) ∧
      Dhcp.ClientStep s (.recv rd.msg false self.now.val) s' [] := by
  have hsp : s.phase = phaseOf self.phase := href.1
  have hsht : s.htype = ofU8 self.config.htype := href.2.1
  have hshw : s.hw = ofBytes (DhcpEngineSend.hwOf self.config) := href.2.2.1
  obtain ⟨vals, -, hvals, -⟩ := hvlaw self.arenas.values
  have hscid : s.clientId = (DhcpEngineSend.clientIdOf self.config vals.val).map ofBytes :=
    href.2.2.2.1 vals hvals
  obtain ⟨-, -, -, h240, hmax⟩ := DhcpRfc.accepted sl message.reading hdec
  obtain ⟨idx', hbuild, -⟩ := DhcpIndex.build_spec self.index sl message.reading.overload h240 hmax
  obtain ⟨rd, b, scratch', hrd, hid, -, hbid⟩ :=
    identified_spec asRef cl inst { self with index := idx' } message sl hasRef hdec self.index
      hbuild hlaw hscr vals hvals
  have hsm : s.matches rd.msg := hmatchIn rd hrd
  have hbtrue : b = true := by
    apply hbid.2
    have hm := hsm.2.2
    rw [hscid, hsht, hshw] at hm
    exact hm
  have hnakType : rd.msg.msgType = some .nak := by
    obtain ⟨r, hr, hv⟩ := DhcpRfc.decode_rfc sl
    rw [hdec, Result.ok.injEq] at hr; subst hr
    obtain ⟨rd2, hrd2, -, hmt, -⟩ := hv
    rw [hrd, Except.ok.injEq] at hrd2; subst hrd2
    rw [hkind] at hmt
    exact hmt
  have hsp4 : s.phase = .requesting ∨ s.phase = .rebooting ∨ s.phase = .renewing ∨ s.phase = .rebinding := by
    rcases hp with h | h | h | h <;> rw [h] at hsp <;> simp [phaseOf] at hsp <;> simp [hsp]
  let s' : Dhcp.ClientState :=
    { s with phase := .init, lease := none, chosen := none, offers := [], checking := none,
             remembered := none,
             noReuse := (if s.phase = .rebooting then (s.remembered.map (·.addr)).toList
                         else []) ++ s.noReuse }
  have hstep : Dhcp.ClientStep s (.recv rd.msg false self.now.val) s' [] :=
    Dhcp.ClientStep.nak s rd.msg false self.now.val hsp4 hsm hnakType
  have hnak : Client.answer asRef cl inst EInst { self with index := idx', arenas := { self.arenas with scratch := scratch' } } entropy message =
      Client.nak asRef cl inst EInst { self with index := idx', arenas := { self.arenas with scratch := scratch' } } entropy := by
    unfold Client.answer
    rw [hkind]
  have hbranch : Client.input asRef cl inst EInst self entropy message =
      Client.nak asRef cl inst EInst { self with index := idx', arenas := { self.arenas with scratch := scratch' } } entropy := by
    unfold Client.input
    have hne : (message.reading.header.xid != self.xid) = false := by simp [hxid]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hasRef, bind_ok, uncurry, hbuild, hid, hbtrue]
    rcases hp with h | h | h | h <;> (simp only [h]; simpa [h] using hnak)
  rw [hbranch]
  unfold Client.nak
  have hreb : Client.rebooting asRef cl inst { self with index := idx', arenas := { self.arenas with scratch := scratch' } } =
      ok (match self.phase with | Phase.Rebooting => true | _ => false) := by
    unfold Client.rebooting; dsimp only; cases self.phase <;> rfl
  rw [hreb, bind_ok]
  set isReb : Bool := match self.phase with | Phase.Rebooting => true | _ => false
  have hisReb : self.phase = Phase.Rebooting → isReb = true := fun h => by simp [isReb, h]
  have h0 : (0#u64).val = 0 := rfl
  cases hls : self.lease with
  | none =>
    simp only [bind_ok, uncurry]
    let self1 : Client B M V D W S OFFERS OUT := {
      self with
        index := idx', arenas := { self.arenas with scratch := scratch' },
        reboot_rejected := self.reboot_rejected || isReb,
        previous_address := none, lease := none }
    obtain ⟨t, ei', a, hres, -, hlo, -⟩ := restart_spec asRef cl inst EInst
      self1 entropy self.nak_backoff_ms hn he hnb x hb
    obtain ⟨i, hi⟩ := nak_backoff_next_ok self.nak_backoff_ms self.config.nak_backoff_milliseconds_max
    rw [hres, bind_ok, hi, bind_ok]
    dsimp only [self1] at hlo
    refine ⟨rd, _, t, s', hrd, rfl,
      ⟨rfl, hsht, hshw, href.2.2.2.1, href.2.2.2.2.1, rfl, fun h => by cases h⟩,
      rfl, rfl, rfl, rfl, rfl, by omega,
      timer_none_after_init asRef cl inst _ t rfl rfl rfl rfl (by dsimp only [self1]; omega),
      fun h => by simp [self1, hisReb h], hstep⟩
  | some l =>
    simp only [bind_ok, uncurry]
    let self1 : Client B M V D W S OFFERS OUT := {
      self with
        index := idx', arenas := { self.arenas with scratch := scratch' },
        reboot_rejected := self.reboot_rejected || isReb,
        previous_address := some l.configuration.address, lease := some l }
    obtain ⟨q', hnot, -⟩ := notice_spec asRef cl inst
      self1 xs hq (.StopAddress l.configuration.address) hroom
    rw [hnot, bind_ok]
    let self2 : Client B M V D W S OFFERS OUT := { self1 with outputs := q' }
    obtain ⟨t, ei', a, hres, -, hlo, -⟩ := restart_spec asRef cl inst EInst
      self2 entropy self.nak_backoff_ms hn he hnb x hb
    obtain ⟨i, hi⟩ := nak_backoff_next_ok self.nak_backoff_ms self.config.nak_backoff_milliseconds_max
    rw [hres, bind_ok, hi, bind_ok]
    dsimp only [self2, self1] at hlo
    refine ⟨rd, _, t, s', hrd, rfl,
      ⟨rfl, hsht, hshw, href.2.2.2.1, href.2.2.2.2.1, rfl, fun h => by cases h⟩,
      rfl, rfl, rfl, rfl, rfl, by omega,
      timer_none_after_init asRef cl inst _ t rfl rfl rfl rfl (by dsimp only [self2, self1]; omega),
      fun h => by simp [self2, self1, hisReb h], hstep⟩

/-! ## Probe transitions (`Client.probe`: Clear → `ackBound`, InUse → `ackDecline`) -/

/-- `Client.probe` with `ProbeResult.Clear` on a matching candidate address binds the lease,
transitions to `Phase.Bound`, queues `Notice.Initialized` and `Output.AnnounceAddress`
(`ClientAnnounceShould`), preserves `ClientRefines`, and witnesses `Dhcp.ClientStep.ackBound`
(RFC 2131 §3.1, §4.4.1). -/
theorem probe_clear_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (cand : Lease B) (xs : List (Output B))
    (hcl : ∀ b : B, cl.clone b = ok b)
    (hq : QueueProofs.Holds self.outputs xs)
    (hOUT : 6 ≤ OUT.val) (hlen : xs.length + 6 ≤ OUT.val)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (htries : self.tries.val ≤ 2 ^ 62)
    (hcand : self.candidate = some cand)
    (hnotexp : Dhcp.ltT (some self.now.val) (cand.expires.map (·.val)) = true)
    (hnott2 : Dhcp.ltT (some self.now.val) (cand.t2.map (·.val)) = true)
    (hnott1 : Dhcp.ltT (some self.now.val) (cand.t1.map (·.val)) = true)
    (s : Dhcp.ClientState) (ack : Dhcp.Message)
    (href : ClientRefines inst self s)
    (hsp : s.phase = .requesting ∨ s.phase = .rebooting)
    (hsm : s.matches ack) (hmt : ack.msgType = some .ack)
    (hlo : s.LeaseOf ack (leaseOf cand))
    (hnoReuse : s.phase = .rebooting → (leaseOf cand).addr ∉ s.noReuse) :
    ∃ self' q' s',
      Client.probe asRef cl inst EInst self entropy cand.configuration.address ProbeResult.Clear =
        ok (Answer.Consumed, self') ∧
      ClientRefines inst self' s' ∧
      self'.phase = Phase.Bound ∧
      self'.lease = some cand ∧
      self'.candidate = none ∧
      self'.outputs = q' ∧
      (QueueProofs.Holds q' (xs ++ [.Notice (.Initialized cand.configuration),
          .AnnounceAddress cand.configuration.address]) ∨
        ∃ old, self.previous_address = some old ∧ old ≠ cand.configuration.address ∧
          QueueProofs.Holds q' (xs ++ [.Notice (.Initialized cand.configuration),
            .AnnounceAddress cand.configuration.address,
            .Notice (.AddressChanged old cand.configuration.address)])) ∧
      Dhcp.ClientStep s (.recv ack false self.now.val) s' [] ∧
      Dhcp.ClientAnnounceShould (fun a => a = ofU32 cand.configuration.address) s
        (.recv ack false self.now.val) s' := by
  have hcfgClone : Configuration.Insts.CoreCloneClone.clone cl cand.configuration = ok cand.configuration := by
    unfold Configuration.Insts.CoreCloneClone.clone
    cases cand.configuration with
    | mk address source vendor covered broadcast =>
      cases source with
      | none => rfl
      | some r =>
        simp only [Received.Insts.CoreCloneClone.clone,
          dhcp.Message.Insts.CoreCloneClone.clone, hcl r.payload, bind_ok]
  have hself : { self with candidate := some cand } = self := by cases self; cases hcand; rfl
  unfold Client.probe
  simp only [within_true asRef cl inst self hn he htries, bind_ok, uncurry, hcand, decide_true, ↓reduceIte, hself]
  rw [output_room_spec asRef cl inst self xs hq hOUT hlen, bind_ok]
  simp only [↓reduceIte]
  unfold Client.bind
  simp only [core.option.Option.take, uncurry, hcand, hcfgClone, bind_ok]
  let selfB : Client B M V D W S OFFERS OUT := {
    self with
      next_at := none, phase := Phase.Bound, lease := some cand,
      candidate := none, chosen := none, remembered := none }
  obtain ⟨a, hclr⟩ := clear_offers_spec asRef cl inst selfB
  rw [hclr, bind_ok]
  let selfB1 : Client B M V D W S OFFERS OUT := {
    selfB with choose_at := none, offer_count := 0#usize, offers := a }
  obtain ⟨q1, hn1, hq1⟩ := notice_spec asRef cl inst selfB1 xs hq (.Initialized cand.configuration) (by omega)
  rw [hn1, bind_ok]
  let selfB2 : Client B M V D W S OFFERS OUT := { selfB1 with outputs := q1 }
  obtain ⟨q2, hp2, hq2⟩ := push_spec asRef cl inst selfB2 (xs ++ [.Notice (.Initialized cand.configuration)])
    hq1 (.AnnounceAddress cand.configuration.address) (by simp; omega)
  rw [hp2, bind_ok]
  have htimer : ∀ (q : fictionet_core.queue.Queue (Output B) OUT),
      Client.timer asRef cl inst { selfB2 with outputs := q } = ok none := by
    intro q
    unfold Client.timer Client.timer_after_expiry
    dsimp only [selfB2, selfB1, selfB]
    rw [reached_iff_ltT, reached_iff_ltT, reached_iff_ltT, hnotexp, hnott2, hnott1]
    simp [reached_spec]
  let s' : Dhcp.ClientState :=
    { s with phase := .bound, lease := some (leaseOf cand),
             remembered := some (leaseOf cand),
             noReuse := if s.phase = .requesting
                        then s.noReuse.filter (· ≠ (leaseOf cand).addr)
                        else s.noReuse }
  have hstep : Dhcp.ClientStep s (.recv ack false self.now.val) s' [] :=
    Dhcp.ClientStep.ackBound s ack self.now.val (leaseOf cand) hsp hsm hmt hlo
      hnotexp hnoReuse
  have hann : Dhcp.ClientAnnounceShould (fun a => a = ofU32 cand.configuration.address) s
      (.recv ack false self.now.val) s' := by
    intro _ _ _ l' _ _ _ hl'
    simp only [s', Option.some.injEq] at hl'
    rw [← hl']
    rfl
  have hrefB : ∀ (q : fictionet_core.queue.Queue (Output B) OUT), ClientRefines inst { selfB2 with outputs := q } s' := fun q =>
    ⟨rfl, href.2.1, href.2.2.1, href.2.2.2.1, href.2.2.2.2.1, rfl, fun h => by cases h⟩
  cases hprev : self.previous_address with
  | none =>
    simp only [bind_ok]
    have hprevEq : { selfB2 with previous_address := none, outputs := q2 } = { selfB2 with outputs := q2 } := by
      cases self; cases hprev; rfl
    rw [hprevEq, pump_idle asRef cl inst EInst { selfB2 with outputs := q2 } entropy (htimer q2), bind_ok]
    exact ⟨_, q2, s', rfl, hrefB q2, rfl, rfl, rfl, rfl, Or.inl (by simpa [List.append_assoc] using hq2), hstep, hann⟩
  | some old =>
    by_cases hne : old = cand.configuration.address
    · have hbne : (old != cand.configuration.address) = false := by simp [hne]
      simp only [hbne, Bool.false_eq_true, ↓reduceIte, bind_ok]
      have hprevEq : { selfB2 with previous_address := some old, outputs := q2 } = { selfB2 with outputs := q2 } := by
        cases self; cases hprev; rfl
      rw [hprevEq, pump_idle asRef cl inst EInst { selfB2 with outputs := q2 } entropy (htimer q2), bind_ok]
      exact ⟨_, q2, s', rfl, hrefB q2, rfl, rfl, rfl, rfl, Or.inl (by simpa [List.append_assoc] using hq2), hstep, hann⟩
    · have hbne : (old != cand.configuration.address) = true := by simp [hne]
      simp only [hbne, ↓reduceIte]
      let selfB3 : Client B M V D W S OFFERS OUT := { selfB2 with previous_address := some old, outputs := q2 }
      obtain ⟨q3, hn3, hq3⟩ := notice_spec asRef cl inst selfB3
        (xs ++ [.Notice (.Initialized cand.configuration)] ++ [.AnnounceAddress cand.configuration.address]) hq2
        (.AddressChanged old cand.configuration.address) (by simp; omega)
      rw [hn3, bind_ok]
      have hselfB3 : { selfB3 with outputs := q3 } = { selfB2 with outputs := q3 } := by
        cases self; cases hprev; rfl
      rw [hselfB3, pump_idle asRef cl inst EInst { selfB2 with outputs := q3 } entropy (htimer q3), bind_ok]
      exact ⟨_, q3, s', rfl, hrefB q3, rfl, rfl, rfl, rfl,
        Or.inr ⟨old, rfl, hne, by simpa [List.append_assoc] using hq3⟩, hstep, hann⟩

/-- `Client.probe` with `ProbeResult.InUse` on a matching candidate address sends `DHCPDECLINE`,
restarts in `Phase.Init` after at least 10 seconds (`DeclineRestartShould`), preserves
`ClientRefines`, and satisfies `Dhcp.ClientStep.ackDecline`, `Dhcp.ClientSendMust`, and
`Dhcp.ClientDestOk` on the engine's actual emitted `send` (RFC 2131 §3.1 step 5, §3.2 step 3, §4.4.1). -/
theorem probe_in_use_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (cand : Lease B) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs)
    (hOUT : 6 ≤ OUT.val) (hlen : xs.length + 6 ≤ OUT.val)
    (vals : Slice U8)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (ofU32 a) = true)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val + 1 ≤ 2 ^ 62)
    (htries : self.tries.val ≤ 2 ^ 62)
    (hcand : self.candidate = some cand)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w)
    (x : U64) (hb : ∀ ei : U64, ei.val = self.entropy_index.val + 1 →
      EInst.bounded entropy ei 9000#u64 = ok x)
    (s : Dhcp.ClientState) (ack : Dhcp.Message)
    (href : ClientRefines inst self s)
    (hsp : s.phase = .requesting ∨ s.phase = .rebooting)
    (hsm : s.matches ack) (hmt : ack.msgType = some .ack)
    (hleaseOf : s.LeaseOf ack (leaseOf cand))
    (hsrv : ack.serverId = some (ofU32 cand.server)) :
    ∃ self' send q' t s',
      Client.probe asRef cl inst EInst self entropy cand.configuration.address ProbeResult.InUse =
        ok (Answer.Consumed, self') ∧
      ClientRefines inst self' s' ∧
      self'.phase = Phase.Init ∧
      self'.lease = none ∧
      self'.candidate = none ∧
      self'.next_at = some t ∧
      Dhcp.DeclineRestartShould self.now.val t.val ∧
      self'.outputs = q' ∧
      QueueProofs.Holds q' (xs ++ [.Send send]) ∧
      send.kind = SendType.Decline ∧
      send.requested_ip = some cand.configuration.address ∧
      send.server_id = some cand.server ∧
      Dhcp.ClientStep s (.recv ack true self.now.val) s'
        [(.decline ack.yiaddr (ofU32 cand.server),
          DhcpEngineSend.sendToMessage self.config vals.val send)] ∧
      Dhcp.ClientSendMust (ofU8 self.config.htype) (ofBytes (DhcpEngineSend.hwOf self.config))
        (.decline ack.yiaddr (ofU32 cand.server))
        (DhcpEngineSend.sendToMessage self.config vals.val send) ∧
      Dhcp.ClientDestOk (.decline ack.yiaddr (ofU32 cand.server))
        (self.config.known_server.map ofU32)
        (DhcpEngineSend.sendToDest send) ∧
      (send.xid = w ∨
        (self.config.transaction_identifiers = .Sequential ∧
          ∃ prev, self.last_xid = some prev ∧ send.xid = U32.wrapping_add prev 1#u32)) := by
  have he0 : self.entropy_index.val ≤ 2 ^ 62 := by omega
  have hself : { self with candidate := some cand } = self := by cases self; cases hcand; rfl
  unfold Client.probe
  simp only [within_true asRef cl inst self hn he0 htries, bind_ok, uncurry, hcand, decide_true, ↓reduceIte, hself]
  rw [output_room_spec asRef cl inst self xs hq hOUT hlen, bind_ok]
  simp only [↓reduceIte]
  unfold Client.decline
  simp only [hcand, bind_ok, uncurry, hself]
  obtain ⟨xid, ei1, hsel, hei1, hxid⟩ := select_xid_spec asRef cl inst EInst self entropy he0 w hw
  rw [hsel]
  simp only [bind_ok, uncurry_apply_pair]
  obtain ⟨send, q', hmsg, hemit, hq'⟩ := emit_selected_spec asRef cl inst
    { self with last_xid := some xid, entropy_index := ei1 }
    (.Decline cand.configuration.address cand.server) xid xs hq (by omega)
  rw [hemit, bind_ok]
  have hfields : send.kind = SendType.Decline ∧
      send.requested_ip = some cand.configuration.address ∧
      send.server_id = some cand.server := by
    unfold Client.message at hmsg
    by_cases ht : self.known_tried
    · simp only [ht, ↓reduceIte, bind_ok, uncurry] at hmsg
      obtain ⟨el, hel⟩ := elapsed_ok asRef cl inst _
      rw [hel, bind_ok, Result.ok.injEq] at hmsg
      rw [← hmsg]; exact ⟨rfl, rfl, rfl⟩
    · cases hk : self.config.known_server <;> (
        simp only [ht, hk, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry] at hmsg
        obtain ⟨el, hel⟩ := elapsed_ok asRef cl inst _
        rw [hel, bind_ok, Result.ok.injEq] at hmsg
        rw [← hmsg]; exact ⟨rfl, rfl, rfl⟩)
  obtain ⟨t, ei', a, hres, -, hlo, -⟩ := restart_spec asRef cl inst EInst
    { self with last_xid := some xid, entropy_index := ei1, outputs := q' }
    entropy 10000#u64 hn (by dsimp only; omega) (by decide) x (hb ei1 hei1)
  rw [hres, bind_ok]
  dsimp only at hlo
  have h10k : (10000#u64).val = 10000 := rfl
  have hdec10 : Dhcp.DeclineRestartShould self.now.val t.val := by
    unfold Dhcp.DeclineRestartShould
    omega
  rw [pump_idle asRef cl inst EInst _ entropy
    (timer_none_after_init asRef cl inst _ t rfl rfl rfl rfl (by dsimp only; omega)),
    bind_ok]
  have hyi : DhcpEngineSend.u32Of cand.configuration.address = ack.yiaddr := hleaseOf.1.1
  let d : Dhcp.Message := DhcpEngineSend.sendToMessage self.config vals.val { send with xid := xid }
  have hmust := DhcpEngineSend.message_client_send_must asRef cl inst
    { self with last_xid := some xid, entropy_index := ei1 }
    (.Decline cand.configuration.address cand.server) ack send vals.val
    (fun _ _ _ hc => by cases hc) hmsg
  have hdest := DhcpEngineSend.message_client_dest_ok asRef cl inst
    { self with last_xid := some xid, entropy_index := ei1 }
    (.Decline cand.configuration.address cand.server) ack send hknown
    (fun _ _ h => by rcases h with h | h <;> cases h) hmsg
  simp only [DhcpEngineSend.kindToClientSend, hyi] at hmust hdest
  have hmust' := client_send_must_xid (DhcpEngineSend.u32Of xid)
    (fun _ _ _ _ h => by cases h) hmust
  let s' : Dhcp.ClientState :=
    { s with phase := .init, lease := none, remembered := none, chosen := none, offers := [] }
  exact ⟨_, { send with xid := xid }, q', t, s', rfl,
    ⟨rfl, href.2.1, href.2.2.1, href.2.2.2.1, href.2.2.2.2.1, rfl, fun h => by cases h⟩,
    rfl, rfl, rfl, rfl, hdec10, rfl, hq', hfields.1, hfields.2.1, hfields.2.2,
    Dhcp.ClientStep.ackDecline s ack self.now.val (ofU32 cand.server) d hsp hsm hmt
      ⟨leaseOf cand, hleaseOf⟩ hsrv,
    hmust', hdest, hxid⟩

/-! ## Command transitions (`Client.command`: Release, Inform, RenewEarly) -/

/-- `Client.command` with `Command.Release` on a bound lease sends `DHCPRELEASE` to `l.server`,
drops `lease`, moves to `Stopped`, emits `StopAddress`, preserves `ClientRefines`, and satisfies
`Dhcp.ClientStep.release`, `Dhcp.ClientSendMust`, and `Dhcp.ClientDestOk` on the engine's actual
emitted `send` (RFC 2131 §3.1 step 6, §4.4.6). -/
theorem command_release_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (l : Lease B) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs)
    (hOUT : 6 ≤ OUT.val) (hlen : xs.length + 6 ≤ OUT.val)
    (vals : Slice U8)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (ofU32 a) = true)
    (hsrv : l.server ≠ BROADCAST)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (htries : self.tries.val ≤ 2 ^ 62)
    (hl : self.lease = some l)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w)
    (s : Dhcp.ClientState) (href : ClientRefines inst self s)
    (hsp : s.phase = .bound ∨ s.phase = .renewing ∨ s.phase = .rebinding) :
    ∃ self' send q' s',
      Client.command asRef cl inst EInst self entropy Command.Release = ok (Answer.Consumed, self') ∧
      ClientRefines inst self' s' ∧
      self'.phase = Phase.Stopped ∧
      self'.lease = none ∧
      self'.outputs = q' ∧
      QueueProofs.Holds q' (xs ++ [.Send send, .Notice (.StopAddress l.configuration.address)]) ∧
      send.kind = SendType.Release ∧
      send.ciaddr = l.configuration.address ∧
      send.server_id = some l.server ∧
      send.destination = l.server ∧
      Dhcp.ClientStep s (.release self.now.val) s'
        [(.release (leaseOf l).addr (leaseOf l).server,
          DhcpEngineSend.sendToMessage self.config vals.val send)] ∧
      Dhcp.ClientSendMust (ofU8 self.config.htype) (ofBytes (DhcpEngineSend.hwOf self.config))
        (.release (leaseOf l).addr (leaseOf l).server)
        (DhcpEngineSend.sendToMessage self.config vals.val send) ∧
      Dhcp.ClientDestOk (.release (leaseOf l).addr (leaseOf l).server)
        (self.config.known_server.map ofU32)
        (DhcpEngineSend.sendToDest send) ∧
      (send.xid = w ∨
        (self.config.transaction_identifiers = .Sequential ∧
          ∃ prev, self.last_xid = some prev ∧ send.xid = U32.wrapping_add prev 1#u32)) := by
  unfold Client.command
  simp only [within_true asRef cl inst self hn he htries, bind_ok,
    output_room_spec asRef cl inst self xs hq hOUT hlen, ↓reduceIte]
  unfold Client.apply
  simp only [hl]
  unfold Client.release
  simp only [core.option.Option.take, uncurry, hl]
  obtain ⟨xid, ei1, hsel, hei1, hxid⟩ := select_xid_spec asRef cl inst EInst
    { self with lease := none } entropy he w hw
  rw [hsel]
  simp only [bind_ok, uncurry_apply_pair]
  obtain ⟨msg, q1, hmsg, hemit, hq1⟩ := emit_selected_spec asRef cl inst
    { self with lease := none, last_xid := some xid, entropy_index := ei1 }
    (.Release l.configuration.address l.server) xid xs hq (by omega)
  rw [hemit, bind_ok]
  obtain ⟨qlen, hqlen, -⟩ := QueueProofs.len_spec q1 (xs ++ [.Send { msg with xid := xid }]) hq1
  rw [hqlen, bind_ok]
  let selfRel : Client B M V D W S OFFERS OUT := {
    self with
      next_at := none, phase := Phase.Stopped, lease := none, candidate := none,
      remembered := none, releasing := some l, release_ahead := qlen, outputs := q1,
      last_xid := some xid, entropy_index := ei1 }
  obtain ⟨q2, hnot, hq2⟩ := notice_spec asRef cl inst selfRel
    (xs ++ [.Send { msg with xid := xid }]) hq1 (.StopAddress l.configuration.address)
    (by simp; omega)
  rw [hnot, bind_ok]
  simp only [bind_ok, uncurry]
  have htimer : Client.timer asRef cl inst { selfRel with outputs := q2 } = ok none := by
    unfold Client.timer Client.timer_after_expiry
    simp [selfRel, reached_spec]
  rw [pump_idle asRef cl inst EInst { selfRel with outputs := q2 } entropy htimer, bind_ok]
  have hfields : msg.kind = SendType.Release ∧ msg.ciaddr = l.configuration.address ∧
      msg.server_id = some l.server ∧ msg.destination = l.server := by
    unfold Client.message at hmsg
    by_cases ht : self.known_tried
    · simp only [ht, ↓reduceIte, bind_ok, uncurry] at hmsg
      obtain ⟨el, hel⟩ := elapsed_ok asRef cl inst _
      rw [hel, bind_ok, Result.ok.injEq] at hmsg
      rw [← hmsg]; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases hk : self.config.known_server <;> (
        simp only [ht, hk, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry] at hmsg
        obtain ⟨el, hel⟩ := elapsed_ok asRef cl inst _
        rw [hel, bind_ok, Result.ok.injEq] at hmsg
        rw [← hmsg]; exact ⟨rfl, rfl, rfl, rfl⟩)
  have hslease : s.lease = some (leaseOf l) := by rw [href.2.2.2.2.2.1, hl]; rfl
  let m : Dhcp.Message := DhcpEngineSend.sendToMessage self.config vals.val { msg with xid := xid }
  have hmust := DhcpEngineSend.message_client_send_must asRef cl inst
    { self with lease := none, last_xid := some xid, entropy_index := ei1 }
    (.Release l.configuration.address l.server) m msg vals.val
    (fun _ _ _ hc => by cases hc) hmsg
  have hdest := DhcpEngineSend.message_client_dest_ok asRef cl inst
    { self with lease := none, last_xid := some xid, entropy_index := ei1 }
    (.Release l.configuration.address l.server) m msg hknown
    (fun _ _ h => by rcases h with h | h <;> cases h; exact hsrv) hmsg
  have hmust' := client_send_must_xid (DhcpEngineSend.u32Of xid)
    (fun _ _ _ _ h => by cases h) hmust
  let s' : Dhcp.ClientState :=
    { s with phase := .init, lease := none, remembered := none, chosen := none }
  exact ⟨_, { msg with xid := xid }, q2, s', rfl,
    ⟨rfl, href.2.1, href.2.2.1, href.2.2.2.1, href.2.2.2.2.1, rfl, fun h => by cases h⟩,
    rfl, rfl, rfl, by simpa [List.append_assoc] using hq2,
    hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2,
    Dhcp.ClientStep.release s (leaseOf l) self.now.val m hsp hslease,
    hmust', hdest, hxid⟩

private theorem u64_1_sub_1 : 1#u64 - 1#u64 = ok 0#u64 := by
  obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (U64.sub_spec (x := 1#u64) (y := 1#u64) (by decide))
  rw [hz]; congr 1; apply UScalar.eq_of_val_eq; simpa using hzv

/-- `Client.command` with `Command.Inform addr` (for valid `Dhcp.hostAddress addr`) from `Stopped`
transitions to `Informing`, sends `DHCPINFORM`, schedules retry, preserves `ClientRefines`, and
satisfies `Dhcp.ClientStep.inform`, `Dhcp.ClientSendMust`, and `Dhcp.ClientDestOk` on the engine's
actual emitted `send` (RFC 2131 §4.4.3). -/
theorem command_inform_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (addr : U32) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs)
    (hOUT : 6 ≤ OUT.val) (hlen : xs.length + 6 ≤ OUT.val)
    (vals : Slice U8)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (ofU32 a) = true)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (htries : self.tries.val ≤ 2 ^ 62)
    (hp : self.phase = Phase.Stopped) (hl : self.lease = none) (hc : self.candidate = none)
    (hhost : Dhcp.hostAddress (ofU32 addr) = true)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w)
    (hbj : ∀ ei : U64, ei.val = self.entropy_index.val + 1 →
      ∃ xj, EInst.bounded entropy ei 2000#u64 = ok xj)
    (s : Dhcp.ClientState) (href : ClientRefines inst self s) :
    ∃ self' send q' t s',
      Client.command asRef cl inst EInst self entropy (Command.Inform addr) = ok (Answer.Consumed, self') ∧
      ClientRefines inst self' s' ∧
      self'.phase = Phase.Informing ∧
      self'.inform_address = some addr ∧
      self'.next_at = some t ∧
      self.now.val + 3000 ≤ t.val ∧
      self'.outputs = q' ∧
      QueueProofs.Holds q' (xs ++ [.Send send]) ∧
      send.kind = SendType.Inform ∧
      send.ciaddr = addr ∧
      send.source = addr ∧
      Dhcp.ClientStep s (.startInform (ofU32 addr) self.now.val) s'
        [(.inform (ofU32 addr),
          DhcpEngineSend.sendToMessage self.config vals.val send)] ∧
      Dhcp.ClientSendMust (ofU8 self.config.htype) (ofBytes (DhcpEngineSend.hwOf self.config))
        (.inform (ofU32 addr))
        (DhcpEngineSend.sendToMessage self.config vals.val send) ∧
      Dhcp.ClientDestOk (.inform (ofU32 addr))
        (self.config.known_server.map ofU32)
        (DhcpEngineSend.sendToDest send) := by
  unfold Client.command
  simp only [within_true asRef cl inst self hn he htries, bind_ok,
    output_room_spec asRef cl inst self xs hq hOUT hlen, ↓reduceIte]
  unfold Client.apply
  have hha : host_address addr = ok true := by
    rw [DhcpEngineValues.host_address_spec addr]
    exact congrArg ok hhost
  simp only [hp, hha, bind_ok, ↓reduceIte]
  unfold Client.start_inform
  let selfInf : Client B M V D W S OFFERS OUT := {
    self with
      phase := Phase.Informing, last_xid := none, started_at := self.now,
      known_tried := false, inform_address := some addr }
  obtain ⟨xid, ei1, hnt, hei1, -⟩ := new_transaction_spec asRef cl inst EInst
    selfInf entropy he w hw
  rw [hnt, bind_ok]
  let selfInf1 : Client B M V D W S OFFERS OUT := {
    selfInf with
      xid := xid, last_xid := some xid, entropy_index := ei1,
      tries := 1#u64, request_at := self.now }
  obtain ⟨send, q1, hmsg, hemit, hq1⟩ := emit_spec asRef cl inst selfInf1 (.Inform addr) xs hq (by omega)
  rw [hemit, bind_ok]
  unfold Client.schedule_retry
  dsimp only [selfInf1, selfInf]
  have h1ne : ¬ ((1#u64 : U64) = 0#u64) := by decide
  have hrc : retry_center 0#u64 = ok 4000#u64 := by unfold retry_center; rfl
  simp only [h1ne, ↓reduceIte, u64_1_sub_1, bind_ok]
  dsimp only [selfInf] at hei1
  obtain ⟨xj, hxj⟩ := hbj ei1 hei1
  obtain ⟨j, hj, hjv⟩ := draw_spec EInst entropy ei1 2000#u64 xj hxj
  rw [hj, bind_ok, hrc, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (U64.add_spec (x := self.now) (y := 4000#u64) (by scalar_tac))
  rw [hi1, bind_ok]
  have h4000 : (4000#u64).val = 4000 := rfl
  have h1000 : (1000#u64).val = 1000 := rfl
  have h2000 : (2000#u64).val = 2000 := rfl
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (U64.sub_spec (x := i1) (y := 1000#u64) (by omega))
  rw [hi2, bind_ok]
  obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (U64.add_spec (x := i2) (y := j) (by scalar_tac))
  rw [hi3, bind_ok]
  obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (U64.add_spec (x := ei1) (y := 1#u64) (by scalar_tac))
  rw [hi4, bind_ok]
  simp only [bind_ok, uncurry]
  let selfInf2 : Client B M V D W S OFFERS OUT := {
    selfInf1 with next_at := some i3, entropy_index := i4, outputs := q1 }
  have htimer : Client.timer asRef cl inst selfInf2 = ok none := by
    unfold Client.timer Client.timer_after_expiry
    simp only [selfInf2, selfInf1, selfInf, hl, hc, bind_ok, uncurry, Bool.false_eq_true, ↓reduceIte]
    have hni3 : ¬ (i3 ≤ self.now) := fun h => by have := (UScalar.le_equiv _ _).1 h; omega
    simp [reached_spec, hni3]
  rw [pump_idle asRef cl inst EInst selfInf2 entropy htimer, bind_ok]
  have hfields : send.xid = xid ∧ send.kind = SendType.Inform ∧ send.ciaddr = addr ∧ send.source = addr := by
    unfold Client.message at hmsg
    cases hk : self.config.known_server <;> (
      simp only [selfInf1, selfInf, hk, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry] at hmsg
      obtain ⟨el, hel⟩ := elapsed_ok asRef cl inst _
      rw [hel, bind_ok] at hmsg
      cases hd : self.discover_sent <;> (
        simp [hd] at hmsg
        rw [← hmsg]; exact ⟨rfl, rfl, rfl, rfl⟩))
  let m : Dhcp.Message := DhcpEngineSend.sendToMessage self.config vals.val send
  have hmust := DhcpEngineSend.message_client_send_must asRef cl inst selfInf1
    (.Inform addr) m send vals.val (fun _ _ _ hc => by cases hc) hmsg
  have hdest := DhcpEngineSend.message_client_dest_ok asRef cl inst selfInf1
    (.Inform addr) m send hknown (fun _ _ h => by rcases h with h | h <;> cases h) hmsg
  let dst : Dhcp.IPv4 := ofU32 send.destination
  let s' : Dhcp.ClientState :=
    { s with phase := .informing, xid := m.xid, sentAt := self.now.val,
             processStartedAt := self.now.val, informAddr := some (ofU32 addr),
             lease := none, remembered := none, chosen := none, offers := [],
             unicastLeft := 0, lastDst := dst, broadcastTried := dst == Dhcp.limitedBroadcast }
  have href' : ClientRefines inst selfInf2 s' := by
    refine ⟨rfl, href.2.1, href.2.2.1, href.2.2.2.1, ?_, by simp [selfInf2, selfInf1, selfInf, hl, s'], fun _ => rfl⟩
    change m.xid = ofU32 xid
    rw [← hfields.1]; rfl
  exact ⟨selfInf2, send, q1, i3, s', rfl, href', rfl, rfl, rfl, by omega, rfl, hq1,
    hfields.2.1, hfields.2.2.1, hfields.2.2.2,
    Dhcp.ClientStep.inform s (ofU32 addr) self.now.val dst 0 m hhost,
    hmust, hdest⟩

end DhcpEngineClient
