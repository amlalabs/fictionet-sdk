import Modbus.Facts.RoundTrip
import Modbus.Spec.ReplyRoundTrip

section

namespace Modbus.RoundTrip
open Modbus
open scoped Modbus
set_option maxRecDepth 100000
theorem _root_.Modbus.CommEvent.ofByte?_toByte (e : CommEvent) : CommEvent.ofByte? e.toByte = some e := by
  cases e with
  | receive c o l b => cases c <;> cases o <;> cases l <;> cases b <;> rfl
  | send r a b n w l => cases r <;> cases a <;> cases b <;> cases n <;> cases w <;> cases l <;> rfl
  | enteredListenOnly => rfl
  | restart => rfl

theorem decodeRequest_length {pdu : Bytes} {q : Request} (h : decodeRequest pdu = .ok q) :
    1 ≤ pdu.length ∧ pdu.length ≤ maxPduLength := by
  unfold decodeRequest at h
  split at h
  · cases h
  · rename_i req hf
    unfold decodeRequestFields at hf
    split at hf
    · cases hf
    · split at hf
      · cases hf
      · next hl => simp only [List.length_cons, maxPduLength] at hl ⊢; omega

/-! ## Writing a reply that decodes -/

/-! ## Writing a reply that decodes -/

theorem functionCode_lt (q : Request) (hq : q.Valid) : q.functionCode < 128 := by
  have h := hq.1
  cases q <;> simp only [Request.functionCode] <;> try omega
  case other fc d =>
    simp only [Request.FieldsValid] at h
    omega

theorem decodeResponse_normal (q : Request) (hq : q.Valid) (d : Bytes) (w : NormalResponse)
    (hl : d.length + 1 ≤ maxPduLength)
    (hn : decodeNormal q (Wire.byte q.functionCode :: d) d = .ok w) :
    decodeResponse q (Wire.byte q.functionCode :: d) = .ok (.normal w) := by
  have hfc := functionCode_lt q hq
  unfold decodeResponse
  rw [decodeRequest_encode q hq]
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons,
    byte_val_lt (show q.functionCode < 256 by omega), hn,
    Except.map]
  split_ifs with hx
  · exact absurd hx (by omega)
  · rfl

theorem parseFileResps_groups : ∀ (subs : List FileReadSub) (gs : List (List Nat)),
    List.Forall₂ (fun s g => g.length = s.recordLength ∧ ∀ v ∈ g, v < 65536) subs gs →
    (∀ g ∈ gs, 1 + 2 * g.length < 256) →
    parseFileResps subs (gs.flatMap groupBytes) = some gs
  | [], [], _, _ => rfl
  | s :: ss, g :: gs, h, hb => by
    obtain ⟨⟨hl, hv⟩, hrest⟩ := List.forall₂_cons.mp h
    have ih := parseFileResps_groups ss gs hrest (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    have hg : 1 + 2 * s.recordLength < 256 := by rw [← hl]; exact hb g List.mem_cons_self
    have htake : (regsBytes g ++ gs.flatMap groupBytes).take (2 * s.recordLength) = regsBytes g := by
      rw [List.take_left' (by rw [length_regsBytes, hl])]
    have hdrop : (regsBytes g ++ gs.flatMap groupBytes).drop (2 * s.recordLength) =
        gs.flatMap groupBytes := by
      rw [List.drop_left' (by rw [length_regsBytes, hl])]
    have hlen : 2 * s.recordLength ≤ (regsBytes g ++ gs.flatMap groupBytes).length := by
      rw [List.length_append, length_regsBytes, hl]; omega
    simp only [List.flatMap_cons, groupBytes, List.cons_append, List.nil_append, parseFileResps,
      byte_val_lt hg, byte_val_lt (show 6 < 256 by omega), hl, hlen, and_self, ↓reduceIte, htake,
      hdrop, regsOf_regsBytes g hv, ih, Option.map_some]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

theorem parseObjects_objects : ∀ (os : List (Nat × Bytes)),
    (∀ o ∈ os, o.1 < 256 ∧ o.2.length < 256) →
    parseObjects os.length (os.flatMap objectBytes) = some os
  | [], _ => rfl
  | o :: os, h => by
    obtain ⟨h1, h2⟩ := h o List.mem_cons_self
    have ih := parseObjects_objects os (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.flatMap_cons, objectBytes, List.cons_append,
      List.nil_append, parseObjects, byte_val_lt h1, byte_val_lt h2, List.length_append]
    split_ifs with hx
    · exact absurd hx (by simp)
    rw [List.take_left' rfl, List.drop_left' rfl, ih]
    rfl

/-- An echo reply ([APP] 6.5, 6.6, 6.15, 6.16): the request's own bytes. -/
theorem echo_encodes (q : Request) (hq : q.Valid) (w : NormalResponse)
    (hecho : ∀ fcb d, encodeRequest q = fcb :: d →
      decodeNormal q (fcb :: d) d = .ok w) :
    decodeResponse q (encodeRequest q) = .ok (.normal w) := by
  have hhead : (encodeRequest q).head? = some (Wire.byte q.functionCode) := by
    cases q <;> rfl
  have hl := decodeRequest_length (decodeRequest_encode q hq)
  rcases he : encodeRequest q with _ | ⟨fcb, d⟩
  · rw [he] at hl; simp at hl
  · rw [he] at hhead hl
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    exact decodeResponse_normal q hq d w (by simpa using hl.2) (hecho _ _ he)

theorem devId_decodes (code : ReadDevIdCode) (obj : Nat) (dr : DevIdResponse)
    (h : DevIdWire code obj dr) :
    decodeNormal (.readDeviceIdentification code obj)
      (encodeNormal (.readDeviceIdentification dr))
      ((encodeNormal (.readDeviceIdentification dr)).drop 1) =
      .ok (.readDeviceIdentification dr) := by
  obtain ⟨hcode, hconf, hnext, hlast, hids, hsize, hres, hind, hlevel, hstream, hascii⟩ := h
  have hconf' : dr.conformity < 256 := by
    simp only [conformityOk, Bool.or_eq_true, decide_eq_true_eq] at hconf
    omega
  have hobj : ∀ o ∈ dr.objects, o.1 < 256 ∧ o.2.length < 256 := by
    intro o ho
    refine ⟨hids o ho, ?_⟩
    have : 2 + o.2.length ≤ (dr.objects.map fun o => 2 + o.2.length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem ho)
    simp only [devIdResponseSize, maxPduLength] at hsize
    omega
  have hcount : dr.objects.length < 256 := by
    have : 2 * dr.objects.length ≤ (dr.objects.map fun o => 2 + o.2.length).sum := by
      clear hobj hids hres hlevel hascii hstream hind
      induction dr.objects with
      | nil => simp
      | cons o os ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    simp only [devIdResponseSize, maxPduLength] at hsize
    omega
  have hmore : (Wire.byte (if dr.moreFollows then 0xFF else 0x00)).val =
      if dr.moreFollows then 0xFF else 0x00 := by
    split <;> rfl
  have hcodev : (Wire.byte code.toNat).val = code.toNat := by cases code <;> rfl
  subst hcode
  simp only [encodeNormal, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
    decodeNormal, byte_val_lt (show 14 < 256 by omega), hcodev, byte_val_lt hconf',
    byte_val_lt hnext, byte_val_lt hcount, parseObjects_objects _ hobj, hmore]
  have f1 : ¬(14 ≠ 14 ∨ dr.code.toNat ≠ dr.code.toNat) := by simp
  have f2 : ¬(conformityOk dr.conformity = false) := by simp [hconf]
  have f3 : ¬¬((if dr.moreFollows = true then 255 else 0) = 0 ∨
      (if dr.moreFollows = true then 255 else 0) = 255) := by
    cases dr.moreFollows <;> simp
  have f4 : ¬((if dr.moreFollows = true then 255 else 0) = 0 ∧ dr.nextObjectId ≠ 0) := by
    cases hm : dr.moreFollows
    · simp [hlast hm]
    · simp
  have f5 : ¬((dr.objects.any fun o => reservedObjectId o.1) = true) := by
    simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true]
    exact hres
  have f6 : ¬(dr.code = ReadDevIdCode.specific ∧
      ¬((if dr.moreFollows = true then 255 else 0) = 0 ∧
        List.map Prod.fst dr.objects = [obj] ∧ 128 ≤ dr.conformity)) := by
    rintro ⟨hc, hn⟩
    obtain ⟨hm, hidsl, hc8⟩ := hind hc
    exact hn ⟨by simp [hm], hidsl, hc8⟩
  have f7 : ¬¬((dr.objects.all fun o =>
      decide (objCategory o.1 ≤ dr.conformity % 128) &&
        (decide (dr.code = ReadDevIdCode.specific) || decide (objCategory o.1 ≤ dr.code.level))) =
      true) := by
    simp only [not_not, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact hlevel
  have f8 : ¬(dr.code ≠ ReadDevIdCode.specific ∧
      ¬(dr.objects ≠ [] ∧ (List.map Prod.fst dr.objects).Nodup ∧
        (Option.map Prod.fst dr.objects.head? = some obj ∨
          2 < obj ∧ Option.map Prod.fst dr.objects.head? = some 0) ∧
        ((if dr.moreFollows = true then 255 else 0) = 0 ∧
            Option.map Prod.fst dr.objects.head? = some 0 →
          ([0, 1, 2].all fun i => decide (i ∈ List.map Prod.fst dr.objects)) = true) ∧
        ((if dr.moreFollows = true then 255 else 0) = 255 →
          dr.nextObjectId ∉ List.map Prod.fst dr.objects ∧
            reservedObjectId dr.nextObjectId = false ∧
            objCategory dr.nextObjectId ≤ min dr.code.level (dr.conformity % 128)))) := by
    rintro ⟨hc, hn⟩
    obtain ⟨s1, s2, s3, s4, s5⟩ := hstream hc
    refine hn ⟨s1, s2, s3, fun hx => ?_, fun hx => s5 ?_⟩
    · have hm : dr.moreFollows = false := by
        cases hm : dr.moreFollows
        · rfl
        · rw [hm] at hx; simp at hx
      have := s4 ⟨hm, hx.2⟩
      simpa [List.all_eq_true] using this
    · cases hm : dr.moreFollows
      · rw [hm] at hx; simp at hx
      · rfl
  have f9 : ¬(dr.objects.all objectValueOk = false) := by
    simp only [Bool.not_eq_false, List.all_eq_true]
    exact hascii
  simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, ↓reduceIte]
  cases dr with
  | mk code conformity moreFollows nextObjectId objects =>
    cases moreFollows <;> rfl

/-- A normal reply with these facts has its canonical bytes as an answer to
the request ([APP] 4.1, 6). -/
theorem encodes_normal (q : Request) (hq : q.Valid) (r : NormalResponse)
    (hr : WireReply q r)
    (hns : ¬ (q = .readExceptionStatus ∨ (∃ d, q = .diagnostics d) ∨ q = .getCommEventCounter ∨
      q = .getCommEventLog ∨ q = .reportServerId)) :
    EncodesResponse q (.normal r) (encodeNormal r) := by
  unfold EncodesResponse
  have hv := hq.1
  cases q <;> cases r <;> simp only [WireReply] at hr
  case readCoils.readCoils a n bs =>
    obtain ⟨ha, hn1, hn2⟩ := hv
    subst hr
    have hc : ceil8 bs.length < 256 := by simp only [ceil8]; omega
    have e : encodeNormal (NormalResponse.readCoils bs) =
        Wire.byte (Request.readCoils a bs.length).functionCode ::
          (Wire.byte (ceil8 bs.length) :: packBits bs) := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · simp only [List.length_cons, length_packBits, maxPduLength, ceil8]; omega
    · simp only [decodeNormal, byte_val_lt hc, length_packBits, ne_eq,
        not_true_eq_false, ↓reduceIte, paddingZero_pack, Bool.true_eq_false, take_unpack_pack]
  case readDiscreteInputs.readDiscreteInputs a n bs =>
    obtain ⟨ha, hn1, hn2⟩ := hv
    subst hr
    have hc : ceil8 bs.length < 256 := by simp only [ceil8]; omega
    have e : encodeNormal (NormalResponse.readDiscreteInputs bs) =
        Wire.byte (Request.readDiscreteInputs a bs.length).functionCode ::
          (Wire.byte (ceil8 bs.length) :: packBits bs) := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · simp only [List.length_cons, length_packBits, maxPduLength, ceil8]; omega
    · simp only [decodeNormal, byte_val_lt hc, length_packBits, ne_eq,
        not_true_eq_false, ↓reduceIte, paddingZero_pack, Bool.true_eq_false, take_unpack_pack]
  case readHoldingRegisters.readHoldingRegisters a n vs =>
    obtain ⟨ha, hn1, hn2⟩ := hv
    obtain ⟨hl, hvs⟩ := hr
    subst hl
    have e : encodeNormal (NormalResponse.readHoldingRegisters vs) =
        Wire.byte (Request.readHoldingRegisters a vs.length).functionCode ::
          (Wire.byte (2 * vs.length) :: regsBytes vs) := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · simp only [List.length_cons, length_regsBytes, maxPduLength]; omega
    · simp only [decodeNormal, byte_val_lt (show 2 * vs.length < 256 by omega),
        length_regsBytes, ne_eq, not_true_eq_false, ↓reduceIte, regsOf_regsBytes vs hvs]
  case readInputRegisters.readInputRegisters a n vs =>
    obtain ⟨ha, hn1, hn2⟩ := hv
    obtain ⟨hl, hvs⟩ := hr
    subst hl
    have e : encodeNormal (NormalResponse.readInputRegisters vs) =
        Wire.byte (Request.readInputRegisters a vs.length).functionCode ::
          (Wire.byte (2 * vs.length) :: regsBytes vs) := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · simp only [List.length_cons, length_regsBytes, maxPduLength]; omega
    · simp only [decodeNormal, byte_val_lt (show 2 * vs.length < 256 by omega),
        length_regsBytes, ne_eq, not_true_eq_false, ↓reduceIte, regsOf_regsBytes vs hvs]
  case readWriteMultipleRegisters.readWriteMultipleRegisters rs rq ws wv vs =>
    obtain ⟨hrs, hrq1, hrq2, -⟩ := hv
    obtain ⟨hl, hvs⟩ := hr
    subst hl
    have e : encodeNormal (NormalResponse.readWriteMultipleRegisters vs) =
        Wire.byte (Request.readWriteMultipleRegisters rs vs.length ws wv).functionCode ::
          (Wire.byte (2 * vs.length) :: regsBytes vs) := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · simp only [List.length_cons, length_regsBytes, maxPduLength]; omega
    · simp only [decodeNormal, byte_val_lt (show 2 * vs.length < 256 by omega),
        length_regsBytes, ne_eq, not_true_eq_false, ↓reduceIte, regsOf_regsBytes vs hvs]
  case writeSingleCoil.writeSingleCoil a b a' b' =>
    obtain ⟨rfl, rfl⟩ := hr
    exact echo_encodes (.writeSingleCoil a b) hq _ (fun fcb d he => by
      simp only [decodeNormal, ← he, ↓reduceIte])
  case writeSingleRegister.writeSingleRegister a v a' v' =>
    obtain ⟨rfl, rfl⟩ := hr
    exact echo_encodes (.writeSingleRegister a v) hq _ (fun fcb d he => by
      simp only [decodeNormal, ← he, ↓reduceIte])
  case writeFileRecord.writeFileRecord subs subs' =>
    subst hr
    exact echo_encodes (.writeFileRecord subs) hq _ (fun fcb d he => by
      simp only [decodeNormal, ← he, ↓reduceIte])
  case maskWriteRegister.maskWriteRegister a n o a' n' o' =>
    obtain ⟨rfl, rfl, rfl⟩ := hr
    exact echo_encodes (.maskWriteRegister a n o) hq _ (fun fcb d he => by
      simp only [decodeNormal, ← he, ↓reduceIte])
  case writeMultipleCoils.writeMultipleCoils a vs a' n =>
    obtain ⟨ha, hn1, hn2⟩ := hv
    obtain ⟨rfl, rfl⟩ := hr
    have e : encodeNormal (NormalResponse.writeMultipleCoils a vs.length) =
        Wire.byte (Request.writeMultipleCoils a vs).functionCode ::
          [Wire.byte (a / 256), Wire.byte a, Wire.byte (vs.length / 256), Wire.byte vs.length] := by
      simp [encodeNormal, u16_eq, Request.functionCode]
    rw [e]
    apply decodeResponse_normal _ hq
    · simp [maxPduLength]
    · simp only [decodeNormal, be16_bytes ha,
        be16_bytes (show vs.length < 65536 by omega), and_self, ↓reduceIte]
  case writeMultipleRegisters.writeMultipleRegisters a vs a' n =>
    obtain ⟨ha, hn1, hn2, -⟩ := hv
    obtain ⟨rfl, rfl⟩ := hr
    have e : encodeNormal (NormalResponse.writeMultipleRegisters a vs.length) =
        Wire.byte (Request.writeMultipleRegisters a vs).functionCode ::
          [Wire.byte (a / 256), Wire.byte a, Wire.byte (vs.length / 256), Wire.byte vs.length] := by
      simp [encodeNormal, u16_eq, Request.functionCode]
    rw [e]
    apply decodeResponse_normal _ hq
    · simp [maxPduLength]
    · simp only [decodeNormal, be16_bytes ha,
        be16_bytes (show vs.length < 65536 by omega), and_self, ↓reduceIte]
  case readFileRecord.readFileRecord subs gs =>
    obtain ⟨-, -, hsize, -⟩ := hv
    have hsum : (gs.flatMap groupBytes).length =
        (subs.map (fun s => 2 + 2 * s.recordLength)).sum := by
      clear hsize hq hns
      induction hr with
      | nil => rfl
      | cons hsg _ ih =>
        simp only [List.flatMap_cons, List.length_append, groupBytes, List.length_cons,
          List.length_nil, length_regsBytes, List.map_cons, List.sum_cons, ih, hsg.1]
    have hb : ∀ g ∈ gs, 1 + 2 * g.length < 256 := by
      intro g hg
      have hle : (groupBytes g).length ≤ (gs.flatMap groupBytes).length := by
        rw [List.length_flatMap]
        exact List.le_sum_of_mem (List.mem_map_of_mem hg)
      simp only [groupBytes, List.length_append, List.length_cons, List.length_nil,
        length_regsBytes] at hle
      omega
    have e : encodeNormal (NormalResponse.readFileRecord gs) =
        Wire.byte (Request.readFileRecord subs).functionCode ::
          (Wire.byte (gs.flatMap groupBytes).length :: gs.flatMap groupBytes) := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · simp only [List.length_cons, hsum, maxPduLength]; omega
    · simp only [decodeNormal,
        byte_val_lt (show (gs.flatMap groupBytes).length < 256 by omega), ne_eq,
        not_true_eq_false, ↓reduceIte, parseFileResps_groups subs gs hr hb]
      split_ifs with hx
      · exact absurd hx (by omega)
      · rfl
  case readFifoQueue.readFifoQueue p vs =>
    obtain ⟨hl, hvs⟩ := hr
    have e : encodeNormal (NormalResponse.readFifoQueue vs) =
        Wire.byte (Request.readFifoQueue p).functionCode ::
          (Wire.byte ((2 + 2 * vs.length) / 256) :: Wire.byte (2 + 2 * vs.length) ::
            Wire.byte (vs.length / 256) :: Wire.byte vs.length :: regsBytes vs) := by
      simp [encodeNormal, u16_eq, Request.functionCode]
    rw [e]
    apply decodeResponse_normal _ hq
    · simp only [List.length_cons, length_regsBytes, maxPduLength]; omega
    · simp only [decodeNormal,
        be16_bytes (show 2 + 2 * vs.length < 65536 by omega),
        be16_bytes (show vs.length < 65536 by omega), length_regsBytes, ne_eq, not_true_eq_false,
        ↓reduceIte, regsOf_regsBytes vs hvs]
      split_ifs with hx
      · exact absurd hx (by omega)
      · rfl
  case canopenGeneralReference.canopenGeneralReference x d =>
    have e : encodeNormal (NormalResponse.canopenGeneralReference d) =
        Wire.byte (Request.canopenGeneralReference x).functionCode ::
          (Wire.byte 13 :: d) := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · simp only [List.length_cons, maxPduLength]; omega
    · simp only [decodeNormal, byte_val_lt (show 13 < 256 by omega),
        ↓reduceIte]
  case readDeviceIdentification.readDeviceIdentification code obj dr =>
    have hlen : (dr.objects.flatMap objectBytes).length =
        (dr.objects.map fun o => 2 + o.2.length).sum := by
      rw [List.length_flatMap]
      congr 1
      apply List.map_congr_left
      intro o _
      simp only [objectBytes, List.length_append, List.length_cons, List.length_nil]
    have hsz := hr.size
    have e : encodeNormal (NormalResponse.readDeviceIdentification dr) =
        Wire.byte (Request.readDeviceIdentification code obj).functionCode ::
          (encodeNormal (.readDeviceIdentification dr)).drop 1 := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · simp only [encodeNormal, List.cons_append, List.nil_append, List.drop_succ_cons,
        List.drop_zero, List.length_cons, hlen]
      simp only [devIdResponseSize, maxPduLength] at hsz ⊢
      omega
    · exact devId_decodes code obj dr hr
  case other.other fc x fc' d =>
    obtain ⟨rfl, hd⟩ := hr
    have e : encodeNormal (NormalResponse.other fc d) =
        Wire.byte (Request.other fc x).functionCode :: d := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · simp only [maxPduLength]; omega
    · rfl
  all_goals (exfalso; exact hns (by simp))

theorem mapM_ofByte_toByte : ∀ es : List CommEvent,
    (es.map CommEvent.toByte).mapM CommEvent.ofByte? = some es
  | [] => rfl
  | e :: es => by
    simp only [List.map_cons, List.mapM_cons, CommEvent.ofByte?_toByte, mapM_ofByte_toByte es]
    rfl

theorem mapM_ofByte_comp_toByte : ∀ es : List CommEvent,
    es.mapM (CommEvent.ofByte? ∘ CommEvent.toByte) = some es
  | [] => rfl
  | e :: es => by
    simp only [List.mapM_cons, Function.comp, CommEvent.ofByte?_toByte, mapM_ofByte_comp_toByte es]
    rfl

theorem length_u16 (n : Nat) : (u16 n).length = 2 := by simp [u16_eq]

/-- Every valid request's serial-line normal replies with these facts have
bytes the decoder reads back ([APP] 6.7-6.10, 6.13). -/
theorem encodes_serial (q : Request) (hq : q.Valid) (r : NormalResponse)
    (hr : WireReply q r)
    (hs : q = .readExceptionStatus ∨ (∃ d, q = .diagnostics d) ∨ q = .getCommEventCounter ∨
      q = .getCommEventLog ∨ q = .reportServerId) :
    EncodesResponse q (.normal r) (encodeNormal r) := by
  unfold EncodesResponse
  rcases hs with rfl | ⟨d, rfl⟩ | rfl | rfl | rfl <;> cases r <;> simp only [WireReply] at hr
  case inl.readExceptionStatus b =>
    have e : encodeNormal (.readExceptionStatus b) =
        Wire.byte (Request.readExceptionStatus).functionCode :: [b] := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · simp [maxPduLength]
    · rfl
  case inr.inr.inl.getCommEventCounter busy n =>
    have e : encodeNormal (.getCommEventCounter busy n) =
        Wire.byte (Request.getCommEventCounter).functionCode ::
          ((if busy then [0xFF, 0xFF] else zz) ++ u16 n) := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · cases busy <;> simp [zz, maxPduLength]
    · rw [u16_eq]
      have h0 : be16 (0x00 : Byte) 0x00 = 0 := rfl
      have h1 : be16 (0xFF : Byte) 0xFF = 0xFFFF := rfl
      cases busy <;> simp [decodeNormal, statusBusy, zz, h0, h1, be16_bytes hr]
  case inr.inr.inr.inl.getCommEventLog busy ec mc es =>
    obtain ⟨hec, hmc, hes⟩ := hr
    have e : encodeNormal (.getCommEventLog busy ec mc es) =
        Wire.byte (Request.getCommEventLog).functionCode ::
          (Wire.byte (6 + es.length) :: ((if busy then [0xFF, 0xFF] else zz) ++ u16 ec ++
            u16 mc ++ es.map CommEvent.toByte)) := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · cases busy <;> simp [zz, maxPduLength] <;> omega
    · rw [u16_eq, u16_eq]
      have hb : (Wire.byte (6 + es.length)).val = 6 + es.length := byte_val_lt (by omega)
      have h0 : be16 (0x00 : Byte) 0x00 = 0 := rfl
      have h1 : be16 (0xFF : Byte) 0xFF = 0xFFFF := rfl
      have c1 : ¬ (70 < 6 + es.length) := by omega
      have c2 : es.length + 6 = 6 + es.length := Nat.add_comm _ _
      cases busy <;>
        simp [decodeNormal, statusBusy, zz, be16_bytes hec, be16_bytes hmc, hb, h0, h1, c1, c2,
          mapM_ofByte_comp_toByte]
  case inr.inr.inr.inr.reportServerId data =>
    obtain ⟨hl, hany⟩ := hr
    have e : encodeNormal (.reportServerId data) =
        Wire.byte (Request.reportServerId).functionCode :: (Wire.byte data.length :: data) := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · simp [maxPduLength]; omega
    · have hb : (Wire.byte data.length).val = data.length := byte_val_lt (by omega)
      simp only [decodeNormal, hb, ne_eq, not_true_eq_false, ↓reduceIte, hany]
  case inr.inl.diagnostics r =>
    have hv := hq.1
    cases d <;> cases r <;> simp only [DiagReply] at hr
    case returnQueryData.returnQueryData x x' =>
      subst x'
      obtain ⟨-, hlen⟩ := hv
      have e : encodeNormal (.diagnostics (.returnQueryData x)) =
          Wire.byte (Request.diagnostics (.returnQueryData x)).functionCode ::
            (Wire.byte (0 / 256) :: Wire.byte 0 :: x) := by
        simp [encodeNormal, DiagResponse.wire, u16_eq, Request.functionCode]
      rw [e]
      apply decodeResponse_normal _ hq
      · simp [maxPduLength]; omega
      · simp [decodeNormal, decodeDiagResponse, be16_bytes (show 0 < 65536 by omega),
          DiagRequest.sub, DiagSub.code]
    case restartCommunications.restartCommunications cl cl' =>
      subst cl'
      have e : encodeNormal (.diagnostics (.restartCommunications cl)) =
          Wire.byte (Request.diagnostics (.restartCommunications cl)).functionCode ::
            (Wire.byte (1 / 256) :: Wire.byte 1 :: (if cl then [0xFF, 0x00] else zz)) := by
        simp [encodeNormal, DiagResponse.wire, u16_eq, Request.functionCode]
      rw [e]
      apply decodeResponse_normal _ hq
      · cases cl <;> simp [zz, maxPduLength]
      · cases cl <;> simp [decodeNormal, decodeDiagResponse, be16_bytes (show 1 < 65536 by omega),
          DiagRequest.sub, DiagSub.code, DiagRequest.data, zz]
    case returnDiagnosticRegister.diagnosticRegister v =>
      have e : encodeNormal (.diagnostics (.diagnosticRegister v)) =
          Wire.byte (Request.diagnostics .returnDiagnosticRegister).functionCode ::
            (Wire.byte (2 / 256) :: Wire.byte 2 :: Wire.byte (v / 256) :: Wire.byte v :: []) := by
        simp [encodeNormal, DiagResponse.wire, u16_eq, Request.functionCode]
      rw [e]
      apply decodeResponse_normal _ hq
      · simp [maxPduLength]
      · simp [decodeNormal, decodeDiagResponse, be16_bytes (show 2 < 65536 by omega),
          be16_bytes hr, DiagRequest.sub, DiagSub.code]
    case changeAsciiInputDelimiter.changeAsciiInputDelimiter c c' =>
      subst c'
      have e : encodeNormal (.diagnostics (.changeAsciiInputDelimiter c)) =
          Wire.byte (Request.diagnostics (.changeAsciiInputDelimiter c)).functionCode ::
            (Wire.byte (3 / 256) :: Wire.byte 3 :: c :: 0x00 :: []) := by
        simp [encodeNormal, DiagResponse.wire, u16_eq, Request.functionCode]
      rw [e]
      apply decodeResponse_normal _ hq
      · simp [maxPduLength]
      · simp [decodeNormal, decodeDiagResponse, be16_bytes (show 3 < 65536 by omega),
          DiagRequest.sub, DiagSub.code, DiagRequest.data]
    case clearCountersAndDiagnosticRegister.clearCountersAndDiagnosticRegister =>
      have e : encodeNormal (.diagnostics .clearCountersAndDiagnosticRegister) =
          Wire.byte (Request.diagnostics .clearCountersAndDiagnosticRegister).functionCode ::
            (Wire.byte (0x0A / 256) :: Wire.byte 0x0A :: zz) := by
        simp [encodeNormal, DiagResponse.wire, u16_eq, Request.functionCode]
      rw [e]
      apply decodeResponse_normal _ hq
      · simp [zz, maxPduLength]
      · simp [decodeNormal, decodeDiagResponse, be16_bytes (show 0x0A < 65536 by omega),
          DiagRequest.sub, DiagSub.code]
    case counter.counter c c' v =>
      obtain ⟨rfl, hv'⟩ := hr
      have hc : c'.code < 65536 := by cases c' <;> simp [DiagCounter.code]
      have e : encodeNormal (.diagnostics (.counter c' v)) =
          Wire.byte (Request.diagnostics (.counter c')).functionCode ::
            (Wire.byte (c'.code / 256) :: Wire.byte c'.code :: Wire.byte (v / 256) ::
              Wire.byte v :: []) := by
        simp [encodeNormal, DiagResponse.wire, u16_eq, Request.functionCode]
      rw [e]
      apply decodeResponse_normal _ hq
      · simp [maxPduLength]
      · simp [decodeNormal, decodeDiagResponse, be16_bytes hc, be16_bytes hv', DiagRequest.sub,
          DiagSub.code]
    case clearOverrunCounterAndFlag.clearOverrunCounterAndFlag =>
      have e : encodeNormal (.diagnostics .clearOverrunCounterAndFlag) =
          Wire.byte (Request.diagnostics .clearOverrunCounterAndFlag).functionCode ::
            (Wire.byte (0x14 / 256) :: Wire.byte 0x14 :: zz) := by
        simp [encodeNormal, DiagResponse.wire, u16_eq, Request.functionCode]
      rw [e]
      apply decodeResponse_normal _ hq
      · simp [zz, maxPduLength]
      · simp [decodeNormal, decodeDiagResponse, be16_bytes (show 0x14 < 65536 by omega),
          DiagRequest.sub, DiagSub.code]

/-- Every valid reply to a valid request has an encoding the decoder accepts
back: `encodeNormal` of it ([APP] 4.1, 6). -/
theorem encodes_reply (q : Request) (hq : q.Valid) (r : NormalResponse) (hr : WireReply q r) :
    EncodesResponse q (.normal r) (encodeNormal r) := by
  by_cases hs : q = .readExceptionStatus ∨ (∃ d, q = .diagnostics d) ∨ q = .getCommEventCounter ∨
      q = .getCommEventLog ∨ q = .reportServerId
  · exact encodes_serial q hq r hr hs
  · exact encodes_normal q hq r hr hs

theorem _root_.Modbus.ExceptionCode.ofByte?_toByte (x : ExceptionCode) : ExceptionCode.ofByte? x.toByte = some x := by
  cases x <;> rfl

/-- Every exception code a server may give for a valid request has its
exception response, the function code plus 0x80 and the code, read back
by the decoder as that response ([APP] 4.1, 7; [TCP] 4.4.1.3). -/
theorem encodes_exception (q : Request) (hq : q.Valid) (x : ExceptionCode)
    (hx : q.raises x = true) :
    EncodesResponse q (.exception (exceptionFunctionCode q.functionCode) x.toByte)
      [Wire.byte (exceptionFunctionCode q.functionCode), x.toByte] := by
  have hfc := functionCode_lt q hq
  unfold EncodesResponse decodeResponse
  rw [decodeRequest_encode q hq]
  have hb : (Wire.byte (exceptionFunctionCode q.functionCode)).val =
      exceptionFunctionCode q.functionCode := byte_val_lt (by simp [exceptionFunctionCode]; omega)
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons,
    List.length_nil, hb, ExceptionCode.ofByte?_toByte, hx]
  have h1 : ¬ (0 + 1 + 1 > maxPduLength) := by simp [maxPduLength]
  have h2 : ¬ (exceptionFunctionCode q.functionCode = q.functionCode) := by
    simp [exceptionFunctionCode]
  simp only [h1, h2, ↓reduceIte]

/-- [APP] 4.1: a user-defined function reply carries at most 252 data
octets; with 252 it has bytes the decoder reads back. -/
theorem other_252 (fc : Nat) (x d : Bytes) (hq : (Request.other fc x).Valid)
    (hd : d.length = 252) :
    EncodesResponse (Request.other fc x) (.normal (.other fc d)) (encodeNormal (.other fc d)) :=
  encodes_reply _ hq (.other fc d) ⟨rfl, by omega⟩

end Modbus.RoundTrip

end
