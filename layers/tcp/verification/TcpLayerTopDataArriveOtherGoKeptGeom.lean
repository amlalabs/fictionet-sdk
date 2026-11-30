import TcpLayerTopDataArriveOtherGoKeptFinWait

/-! # Accepted text outside `TailGeometry` reaches the retained FIN (`TcpLayerTopDataArriveOtherGoKeptGeom`)

RFC 9293 section 3.10.7.4, eighth check. On a row that takes text and keeps no FIN of its own
(`recv.fin = false`), a segment outside `TcpLayerTopDataGeneralGo.TailGeometry` has a retained
FIN (`KeptFin`), text, text that reaches RCV.NXT in order (not `KeptFinOffNext`), and a capped
take that does not stop before the FIN's backing run (not `CappedTextBeforeFinRun`); the backing
run exists (`RowMatchesInc.kept_fin_backed`). So its in-order text reaches the FIN's backing run:
the geometry of `KeptJoinText` (ESTABLISHED) and `KeptJoinTextFw` (FIN-WAIT-1, FIN-WAIT-2).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

set_option autoImplicit false

namespace TcpLayerTopDataArriveOtherGoKeptGeom

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem}

/-- The receive geometry of in-order text whose capped take reaches a retained FIN's backing
run (the last conjuncts of `KeptJoinText` and `KeptJoinTextFw`). -/
abbrev JoinGeom (laws : TcpStorageLaws mem) (c : conn.Conn Bf Rn) (sg : arrive.Seg) : Prop :=
  ∃ position textPosition : U64,
    seq.lift_seq c.recv.next sg.seq = ok position ∧
    position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition ∧
    textPosition.val ≤ c.recv.next.val ∧
    c.recv.next.val - textPosition.val < sg.text.val ∧
    ∃ held ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val ∧
      held.1 ≤ c.recv.next.val + min
        (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
          (c.recv.edge.val - c.recv.next.val))
          (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val)

/-- **A segment outside `TailGeometry` reaches the retained FIN**: on a row with a 4-tuple, no FIN
taken yet, a SYN-free segment and RCV.NXT below 2^62, a segment outside `TailGeometry` has a
retained FIN, and its in-order text's capped take reaches the FIN's backing run (`JoinGeom`). -/
theorem joinGeom_of_not_tailGeometry {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    {c : conn.Conn Bf Rn} {sg : arrive.Seg}
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hft : HasFourTuple c.state) (hrfin : c.recv.fin = false)
    (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8) (hB2 : c.recv.next.val < 2 ^ 62)
    (htg : ¬ TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) :
    TcpLayerArrive.KeptFin c ∧ JoinGeom laws c sg := by
  have kept : TcpLayerArrive.KeptFin c := by
    by_contra h0
    exact htg (Or.inl h0)
  have hasText : sg.text > 0#usize := by
    by_contra h0
    exact htg (Or.inr (Or.inr (Or.inl ⟨kept, h0⟩)))
  obtain ⟨position, run0, value0⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hB2)
  have inOrder : position.val ≤ c.recv.next.val ∧ c.recv.next.val < position.val + sg.text.val := by
    rw [value0]
    by_contra h0
    apply htg (Or.inr (Or.inr (Or.inr ⟨kept, hasText, ?_⟩)))
    omega
  have h0 : (core.convert.num.FromU64Bool.from false).val = 0 := rfl
  have hpb : position.val + (core.convert.num.FromU64Bool.from false).val ≤
      UScalar.max UScalarTy.U64 := by
    rw [h0]; have := position.hBounds; scalar_tac
  obtain ⟨tp, htp, htpv⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := position)
    (y := core.convert.num.FromU64Bool.from false) hpb)
  have htpe : tp = position := UScalar.eq_of_val_eq (by rw [htpv, h0]; rfl)
  rw [htpe] at htp
  have hflag : ((sg.flags &&& arrive.SYN) != 0#u8) = false := by rw [hsyn0]; rfl
  have hsum : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok position := by rw [hflag]; exact htp
  have hpos : sg.text.val > 0 := hasText
  obtain ⟨held, member, finish⟩ :=
    hm.kept_fin_backed hft (TcpLayerTopDataGeneralGo.isSome_of_keptFin hrfin kept)
  refine ⟨kept, position, position, run0, hsum, inOrder.1, by omega, held, member, finish, ?_⟩
  by_contra hlt
  exact htg (Or.inr (Or.inl ⟨kept, position, position, run0, hsum, inOrder.1, by omega,
    held, member, finish, by omega⟩))

/-- **ESTABLISHED accepted text outside `TailGeometry` is `KeptJoinText`.** -/
theorem keptJoinText_of_not_tailGeometry {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    {c : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg}
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hest : c.state = .Established) (hacc : rxVerd c arv.segment = .accept)
    (hrfin : c.recv.fin = false)
    (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8) (hB2 : c.recv.next.val < 2 ^ 62)
    (htg : ¬ TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) :
    TcpLayerTopDataArriveOtherGoKeptFin.KeptJoinText laws c arv sg := by
  obtain ⟨kept, geom⟩ :=
    joinGeom_of_not_tailGeometry hm (by rw [hest]; trivial) hrfin hsyn0 hB2 htg
  exact ⟨hest, kept, hacc, geom⟩

/-- **FIN-WAIT-1 / FIN-WAIT-2 accepted text outside `TailGeometry` is `KeptJoinTextFw`.** -/
theorem keptJoinTextFw_of_not_tailGeometry {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    {c : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg}
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hfw : c.state = .FinWait1 ∨ c.state = .FinWait2) (hacc : rxVerd c arv.segment = .accept)
    (hrfin : c.recv.fin = false)
    (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8) (hB2 : c.recv.next.val < 2 ^ 62)
    (htg : ¬ TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg) :
    TcpLayerTopDataArriveOtherGoKeptFinWait.KeptJoinTextFw laws c arv sg := by
  have hft : HasFourTuple c.state := by rcases hfw with e | e <;> rw [e] <;> trivial
  obtain ⟨kept, geom⟩ := joinGeom_of_not_tailGeometry hm hft hrfin hsyn0 hB2 htg
  exact ⟨hfw, kept, hacc, geom⟩

/-- **An old ACK keeps the recovery state**: SEG.ACK below SND.UNA on an ESTABLISHED row takes
no SACK entry, so the ACK check leaves the recovery state as it was
(`TcpLayerTopDataGeneralGoReactCong.same_ack_congestion`). -/
theorem recovery_kept_of_old {c c2 : conn.Conn Bf Rn} {a : Agreed} {p : List Event}
    {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c a p rs0)
    (hest : c.state = .Established)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (old : ack.val < c.send.una.val) :
    c2.congestion.recovery = c.congestion.recovery := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨cg, c3, frame, -, -, h6, h7, -⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim
      env.cong env.cold (Nat.le_trans env.iss_lo env.iss_le_una)
      (Nat.le_of_lt env.max_lim) (Or.inl hest) hgo hlift (Nat.le_of_lt old)
  have hne : ack ≠ c.send.una := fun e => by rw [e] at old; exact Nat.lt_irrefl _ old
  rcases h7 with ⟨h7a, -⟩ | ⟨_, e, -⟩
  · rw [h7a, (h6 (fun e => absurd e hne)).1]
    exact frame.2.2.1
  · exact absurd e hne

/-- The ESTABLISHED SACK entry on an ACK at SND.UNA (RFC 6675 section 5: the ACK check changes
the recovery state) whose in-order text reaches a retained FIN's backing run (RFC 9293 section
3.10.7.4, eighth check), URG set or clear, with or without an ECN-Echo. -/
abbrev KeptJoinSackEntrySlice (laws : TcpStorageLaws mem) (c c2 _c' : conn.Conn Bf Rn)
    (arv : Arrival) (sg : arrive.Seg) (_ack : U64) : Prop :=
  c.state = .Established ∧ TcpLayerArrive.KeptFin c ∧ rxVerd c arv.segment = .accept ∧
    arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
    c2.congestion.recovery ≠ c.congestion.recovery ∧ JoinGeom laws c sg

/-- **The ESTABLISHED accepted segments outside `TailGeometry` and `KeptJoinCase`**: on an
ESTABLISHED row that keeps no FIN of its own, accepted SYN-free text outside `TailGeometry`
reaches the retained FIN (`keptJoinText_of_not_tailGeometry`); outside `KeptJoinCase` its ACK
does not pass SND.UNA and the ACK check changes the recovery state, so SEG.ACK is SND.UNA (an
old ACK keeps it, `recovery_kept_of_old`): `KeptJoinSackEntrySlice`. -/
theorem keptJoinSackEntry_of_not_tailGeometry {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    {rs0 : ReceiveState} {c c2 c' : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment) (hsyn : arv.segment.header.flags.syn = false)
    (hest : c.state = .Established) (hacc : rxVerd c arv.segment = .accept)
    (hrfin : c.recv.fin = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (htg : ¬ TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hnot : ¬ TcpLayerTopDataArriveQuietResidual.KeptJoinCase laws c c2 c' arv sg ack) :
    KeptJoinSackEntrySlice laws c c2 c' arv sg ack := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn sg.flags)
      (by rw [← hfl]; exact hsyn)
  obtain ⟨-, kept, -, geom⟩ :=
    keptJoinText_of_not_tailGeometry (arv := arv) hm hest hacc hrfin hsyn0 hB2 htg
  have hle : ack.val ≤ c.send.una.val := by
    by_contra hgt
    have hadv : c.send.una.val < ack.val := Nat.lt_of_not_le hgt
    cases hurg : arv.segment.header.flags.urg
    · exact hnot (Or.inl ⟨hest, kept, hacc, hurg, hadv, geom⟩)
    · exact hnot (Or.inr (Or.inr ⟨hest, kept, hacc, hurg, Or.inl hadv, geom⟩))
  have hchanged : c2.congestion.recovery ≠ c.congestion.recovery := by
    intro hrk
    cases hurg : arv.segment.header.flags.urg
    · exact hnot (Or.inr (Or.inl ⟨hest, kept, hacc, hurg, hle, hrk, geom⟩))
    · exact hnot (Or.inr (Or.inr ⟨hest, kept, hacc, hurg, Or.inr ⟨hle, hrk⟩, geom⟩))
  have hnoadv := TcpLayerTopCloseArrivePeerFinResidual.peerFin_noadv_of_le env hseg hlift hle
  obtain ⟨lifted, liftRun, -, exactAck⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
  rw [hlift] at liftRun
  obtain rfl := TcpLayerArrive.ok_inj liftRun
  have hsame : ack = c.send.una := by
    rcases Nat.lt_or_eq_of_le hle with hold | heq
    · exact absurd (recovery_kept_of_old env hest hgo hlift hold) hchanged
    · exact UScalar.eq_of_val_eq heq
  exact ⟨hest, kept, hacc, exactAck.mpr hsame, hchanged, geom⟩

end TcpLayerTopDataArriveOtherGoKeptGeom
