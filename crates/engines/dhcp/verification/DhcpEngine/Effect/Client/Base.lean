import FictionetEngineDhcp
import DhcpEngine.Inv.Client.Refines
import DhcpEngine.Effect.Client.Within
import DhcpEngine.Effect.Client.Same
import DhcpEngine.Effect.Client.IdentifierIs
import DhcpEngine.Effect.Client.OutputRoom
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
import DhcpEngine.Effect.Client.Push
import DhcpEngine.Effect.Client.AckFor
import DhcpEngine.Effect.Client.Reached

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineClient

variable {B E M V D W S : Type}

/-! ## Common helper lemmas on translated primitives -/

theorem reached_spec (now : U64) (target : Option U64) :
    reached now target = ok (match target with | none => false | some t => decide (t ≤ now)) := by
  rw [DhcpClientTimers.reached_eq]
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
    (_hOUT : 6 ≤ OUT.val) (hlen : xs.length + 6 ≤ OUT.val) :
    Client.output_room asRef cl inst self = ok true := by
  exact DhcpEffect.output_room_of_room asRef cl inst hq hlen

theorem push_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (item : Output B)
    (hroom : xs.length < OUT.val) :
    ∃ q', Client.push asRef cl inst self item = ok { self with outputs := q' } ∧
      QueueProofs.Holds q' (xs ++ [item]) := by
  obtain ⟨r, q', hp, hres⟩ := QueueProofs.push_spec self.outputs xs hq item
  rcases hres with ⟨-, -, hq'⟩ | ⟨hfull, -⟩
  · exact ⟨q', (DhcpEffect.push_effect asRef cl inst self item _).mpr ⟨r, q', hp, rfl⟩, hq'⟩
  · omega

theorem notice_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (n : Notice B)
    (hroom : xs.length < OUT.val) :
    ∃ q', Client.notice asRef cl inst self n = ok { self with outputs := q' } ∧
      QueueProofs.Holds q' (xs ++ [.Notice n]) :=
  push_spec asRef cl inst self xs hq (.Notice n) hroom

/-! ## Option lookup and `Client.identified` ↔ `Dhcp.ClientState.matches` -/

/-- The scratch arena's laws. -/
abbrev ScratchLawful (inst : Memory M V D W S) : Prop :=
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ScratchSliceU8Inst
    inst.coreconvertAsMutSelf_ScratchSliceU8Inst

/-- The values arena's laws. -/
abbrev ValuesLawful (inst : Memory M V D W S) : Prop :=
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ValuesSliceU8Inst
    inst.coreconvertAsMutSelf_ValuesSliceU8Inst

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
      obtain ⟨sub, hsub, hsubv⟩ := DhcpEffect.ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
          { «end» := UScalar.cast .Usize message.reading.header.hlen } ch hltch)
      simp only [core.slice.index.Slice.index, hsub, bind_ok]
      obtain ⟨hw, hhw, hhwv⟩ := hardware_spec self.config
      rw [hhw, bind_ok, same_u8_eq sub hw, bind_ok]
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
    obtain ⟨endPos, hend, hendv⟩ := DhcpEffect.ok_of_spec (Usize.add_spec (x := pos) (y := n) (by scalar_tac))
    rw [hend, bind_ok]
    obtain ⟨sub, hsub, hsubv⟩ := DhcpEffect.ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := pos, «end» := endPos } sl (by scalar_tac) (by scalar_tac))
    simp only [core.slice.index.Slice.index, hsub, bind_ok]
    rw [identifier_is_eq, bind_ok]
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
    obtain ⟨sub, hsub, hsubv⟩ := DhcpEffect.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := n } rl.scratch_slice hbound)
    simp only [core.slice.index.Slice.index, hsub, bind_ok]
    rw [identifier_is_eq, bind_ok]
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
  rw [DhcpEffect.ack_for_eq]
  unfold DhcpEffect.ackForOf Dhcp.ClientState.requested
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
