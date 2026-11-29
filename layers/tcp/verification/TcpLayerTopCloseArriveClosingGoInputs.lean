import TcpLayerTopCloseArriveClosingGoClasses

/-! # `CloseGoInputs` by ACK class (`TcpLayerTopCloseArriveClosingGoInputs`, SCAFFOLD)

`TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs` for a CLOSING or LAST-ACK row past the ACK
check, split by the class of the ACK. The classes proved on all three states (A with the CUBIC
congestion-avoidance bound as a premise, E, F, E3 at the third duplicate ACK, B advancing without
SACK entry or cut) are in `TcpLayerTopCloseArriveClosingGoClasses`; this module holds the named
open lemmas (one `sorry` each) and the case split `closeGoInputs_holds`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

open TcpLayerTopCloseArriveClosingGoClasses

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoInputs

section Classes

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
  {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
  {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
  {ack : U64} {tv : U32}

set_option hygiene false in
local notation "CTX" => Ctx mem laws config key s s' cs l h now at_ c c2 c' init inc rs net bts arv
  m sg bytes netR decoded sack sack_len ce ack tv

set_option hygiene false in
local notation "OUT" => Out mem laws config key s' l at_ c c' inc net bts arv m sg ack tv

set_option hygiene false in
local notation "X" => xOf c bts arv sg ack tv

set_option hygiene false in
local notation "NM" => slotRecordId at_ c

/-- **The retransmission timer of the processed CLOSING or LAST-ACK row with data outstanding**
(`unacked_retransmit_armed`, RFC 6298 section 5.1), the premise `hretx` of
`close_go_procRowOk_reads` (new on the candidate with `DueInv.unacked_retransmit_armed`). Open: the
CLOSING / LAST-ACK analog of `TcpLayerTopCloseArriveClosingGoTiming.closeWait_go_retransmit_armed`
(that proof reads `closeWait_go_ready` for `c2`'s state and a queued FIN, and the ACK check's RTT
frame `hsame`, which excludes CLOSING and LAST-ACK). -/
theorem close_go_retransmit_armed_closing (H : CTX)
    (hcl : c.state = .Closing ∨ c.state = .LastAck) :
    c'.send.una.val < c'.send.max.val →
      c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock ∨
        (c'.send.fin = conn.Fin.Queued ∧ RowReadyOrDeferred c') ∨ c'.state = .Listen := by
  sorry

/-- The retransmission timer of the processed row with data outstanding: on CLOSE-WAIT
`close_go_retransmit_armed_cw`, on CLOSING / LAST-ACK
`close_go_retransmit_armed_closing`. -/
theorem close_go_retransmit_armed (H : CTX) : RetxArmed c' s'.clock := by
  rcases H.st with hcw | hcl
  · exact close_go_retransmit_armed_cw H hcw
  · exact close_go_retransmit_armed_closing H hcl

/-- **The congestion-avoidance window bound of class A** (`cwnd > ssthresh`, CUBIC) on a CLOSING
or LAST-ACK row: the window grows by at most one SMSS or stays inside `cubicCaBounds`, and
inside its first bound. Open: it needs the CUBIC epoch invariant `cubic_sync`
(plans/proof-shapes/cubic-sync.md, CLAUDE-hard-adv-cong / CODEX: `TcpLayerTopCubicSync.cubic_hcw_bound`
with a state-generic CUBIC call); the same bound is open on ESTABLISHED. -/
theorem classA_cubic_cw_bound_ca (H : CTX) (hA : ClassA c c2 sg ack)
    (hcub : c.settings.algorithm = .Cubic)
    (hgt : c.congestion.ssthresh.val < c.congestion.cwnd.val) :
    c.congestion.cwnd.val < c'.congestion.cwnd.val →
      (c'.congestion.cwnd.val ≤ c.congestion.cwnd.val + c.congestion.mss.val ∨
        c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
          (entries inc.log ++ Entry.received X m ::
            TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf c sg.stamps ack tv) none)).2) ∧
      c'.congestion.cwnd.val ≤ (cubicCaBounds inc.agreed
          (entries inc.log ++ Entry.received X m ::
            TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf c sg.stamps ack tv) none)).1 := by
  sorry

/-- Class S without an ECN-Echo cut. Open: `synRecv_go_cong_sync` widened to CLOSING, a `snd_sync`
source for the advancing case (`go_snd_sync_syn`), `snd_shift_of_slot` without ISS < SND.UNA, and
`close_go_timing_fields`' third-duplicate premise at SND.UNA = ISS (no duplicate ACK there,
`accept_ack` needs `una > iss`). -/
theorem classS_nocut_out (H : CTX) (hS : ClassS c c2 sg ack) (hncut : ¬ eceCut c sg) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr := by
  sorry

/-- Class S with an ECN-Echo cut (`reduced_until` starts at 0, so `handle_ece` cuts at
SND.UNA = ISS). Open: `reducedThisWindow = false` from the cut, i.e. ReductionMarkerCovers
(CLAUDE-reverse-ecn), the same item as SYN-RECEIVED's `hcut`. -/
theorem classS_cut_out (H : CTX) (hS : ClassS c c2 sg ack) (hcut : eceCut c sg) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr := by
  sorry

/-- Class S: SND.UNA = ISS (CLOSING entered from SYN-RECEIVED; the ACK of our SYN). -/
theorem classS_out (H : CTX) (hS : ClassS c c2 sg ack) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr := by
  by_cases hcut : eceCut c sg
  · exact classS_cut_out H hS hcut
  · exact classS_nocut_out H hS hcut

/-- Class B, an advancing ACK that takes no SACK entry, with an ECN-Echo cut (`handle_ece` runs
before `advance_una_inner` in fast recovery too). Open: the cut's `cwndReduced` with the
fast-recovery record (`adv_reaction_ok_fast` fixes `emit = false`), or `eceCut` excluded in fast
recovery from the reduction marker the entry set (ReductionMarkerCovers, CLAUDE-reverse-ecn). -/
theorem classB_adv_cut_out (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hf : c.congestion.recovery = .Fast) (hadv : c.send.una.val < ack.val)
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) (hcut : eceCut c sg) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr := by
  sorry

/-- Class B, an ACK of nothing new (SEG.ACK ≤ SND.UNA) in fast recovery. Open: the same-ACK
`cong_sync` and `ecn_sync` with recovery kept are ESTABLISHED-only
(`same_ack_cong_sync_slice_tail` takes `hest`); `nonadv_cong` / `nonadv_ecn` need the ACK check's row
outside fast recovery. -/
theorem classB_nonadv_out (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hf : c.congestion.recovery = .Fast) (hle : ack.val ≤ c.send.una.val) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr := by
  sorry

/-- An advancing ACK that takes the SACK entry (`advEntered`: from outside fast recovery, class C,
or after a full ACK in it, class B); `rr` is the entry's loss reaction `entryReaction`. -/
theorem entry_out (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hadv : c.send.una.val < ack.val) (hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr := by
  sorry

/-- Class C: an advancing ACK entering fast recovery (the SACK entry). -/
theorem classC_out (H : CTX) (hC : ClassC c c2 sg ack) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr :=
  entry_out H hC.1 hC.2.2.2 ⟨hC.2.2.1, fun h0 => hC.2.1 h0.1⟩

/-- Class B: in fast recovery, by the ACK: advancing without a SACK entry (`classB_adv_out`, with a
cut `classB_adv_cut_out`), advancing into a SACK entry after a full ACK (`entry_out`), or of
nothing new (`classB_nonadv_out`). -/
theorem classB_out (H : CTX) (hB : ClassB c c2 sg ack) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr := by
  by_cases hadv : c.send.una.val < ack.val
  · by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
    · exact entry_out H hB.1 hadv hent
    by_cases hcut : eceCut c sg
    · exact classB_adv_cut_out H hB.1 hB.2 hadv hent hcut
    · exact classB_adv_out H hB.1 (close_go_retransmit_armed H) hB.2 hadv hent hcut
  · exact classB_nonadv_out H hB.1 hB.2 (Nat.le_of_not_lt hadv)

/-- Class E3 at a SACK entry on an ACK of nothing new that is no third duplicate ACK (RFC 6675
section 5: the scoreboard marks SND.UNA lost, `enter_sack_recovery`); `rr` is the entry's loss
reaction. -/
theorem classE3_sack_out (H : CTX) (hE3 : ClassE3 c c2 sg ack) (hT : ¬ Third c sg ack) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr := by
  sorry

/-- Class E3: an ACK of nothing new entering fast recovery, at the third duplicate ACK or at a
SACK entry. -/
theorem classE3_out (H : CTX) (hE3 : ClassE3 c c2 sg ack) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr := by
  rcases Classical.em (Third c sg ack) with hT | hT
  · exact classE3_third_out H hE3 hT (close_go_retransmit_armed H)
  · exact classE3_sack_out H hE3 hT

/-- Class D: the ECN-Echo cut (waits on reverse ECN). -/
theorem classD_out (H : CTX) (hD : ClassD c c2 sg ack) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr := by
  sorry

/-! ### The case split -/

/-- **`Out` by ACK class** on a CLOSE-WAIT, CLOSING or LAST-ACK row (see the module comment). -/
theorem out_holds (H : CTX) : ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr := by
  by_cases hS : c.send.una = c.send.iss
  · exact classS_out H hS
  have hiu : c.send.iss.val < c.send.una.val := by
    have h0 := H.env.iss_le_una
    have h1 : c.send.una.val ≠ c.send.iss.val := fun h2 => hS (UScalar.eq_of_val_eq h2)
    omega
  by_cases hB : c.congestion.recovery = .Fast
  · exact classB_out H ⟨hiu, hB⟩
  by_cases hent : c2.congestion.recovery = .Fast
  · by_cases hadv : c.send.una.val < ack.val
    · exact classC_out H ⟨hiu, hB, hent, hadv⟩
    · exact classE3_out H ⟨hiu, hB, hent, hadv⟩
  by_cases hD : eceCut c sg
  · exact classD_out H ⟨hiu, hB, hent, hD⟩
  rcases Nat.lt_trichotomy c.send.una.val ack.val with hlt | heq | hgt
  · exact classA_out H ⟨hiu, hB, hent, hD, hlt⟩ (close_go_retransmit_armed H)
      (classA_cubic_cw_bound_ca H ⟨hiu, hB, hent, hD, hlt⟩)
  · exact classE_out H ⟨hiu, hB, hent, hD, heq.symm⟩ (close_go_retransmit_armed H)
  · exact classF_out H ⟨hiu, hB, hent, hD, hgt⟩ (close_go_retransmit_armed H)

/-- **The whole CLOSE-WAIT arm of `other_go`** (the part `CloseWaitClassSlice` leaves: SND.UNA =
ISS, the SACK entries, the ECN-Echo cut, fast recovery on an ACK of nothing new or with a cut,
CUBIC congestion-avoidance growth): `ProcOut` from `out_holds` by `procOut_of_out`. -/
theorem closeWait_procOut_all (H : CTX) :
    ∃ ceHon q samp rest inc' urg,
      TcpLayerTopDataGeneralGo.ProcOut mem laws config key s' cs l
        ((tcpHostForm config.receive_bytes key).clock l now) at_ c c' init inc
        (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg := by
  obtain ⟨_, _, _, _, hout⟩ := out_holds H
  exact procOut_of_out H hout

end Classes

/-! ## `CloseGoInputs` -/

/-- **`CloseGoInputs`** by ACK class (`out_holds`). -/
theorem closeGoInputs_holds : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs net bts arv m sg
    bytes netR decoded sack sack_len ce
    hrel hR hRowsP hNB hDue hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hnc hce
    hce_back hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hingress hact hgo hrun hclk howed hstart
    hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat ack tv hlift htv
  have H : Ctx mem laws config key s s' cs l h now at_ c c2 c' init inc rs net bts arv m sg bytes
      netR decoded sack sack_len ce ack tv :=
    ⟨hrel, hR, hRowsP.1, hNB, hDue, hslot, Or.inr hst, hcs_nm, hmatch0,
      (hRowsP.2 at_ c hslot).last inc (by rw [hcs_nm]; simp), env, hnow, hrecv, hdec, hsg, hbts,
      hrep, hdisc, hnc, hce, hce_back, hnet, hloc, hdst, hsrc, hret, hv1, hv2, hrst, hsyn, hack, hingress,
      hact, hgo, hrun, hclk, howed, hstart, hlen, hkey, hturn, hrepo, hadvo, hdm, hda, hcnt, hother,
      hat, hlift, htv⟩
  obtain ⟨optRtt, optCong, emit, rr, hrr, hstep, hreact, hok⟩ := out_holds H
  exact ⟨optRtt, optCong, emit, rr, hrr, hstep, hreact, hok⟩

end TcpLayerTopCloseArriveClosingGoInputs
