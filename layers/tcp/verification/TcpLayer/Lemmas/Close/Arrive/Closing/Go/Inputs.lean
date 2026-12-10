import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Class.BNonadv
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Class.D
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Class.S.ClassSAnyOut
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ClassBAdvOut
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ClassE3SackOut
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ClassFCong
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.NonadvFinKept
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Entry
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Step
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.ReducedWindowCut
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # `CloseGoInputs` by ACK class (`TcpLayerTopCloseArriveClosingGoInputs`)

`TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs` for a CLOSE-WAIT, CLOSING or LAST-ACK row
past the ACK check, split by the class of the ACK. Classes A, E, F, E3 and B advancing without a
SACK entry, and the retransmission timer of the processed row, are in
`TcpLayerTopCloseArriveClosingGoClasses`; class S (SND.UNA = ISS) in `...ClassS`, class B on an ACK
of nothing new in `...ClassBNonadv`, the advancing SACK entry (classes B and C) in `...Entry`,
class D (the ECN-Echo cut) in `...ClassD` and `...ClassDAdv`. This module holds the case split
`out_holds` and `closeGoInputs_holds`.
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

variable {cookieKey : Option TcpCookieKey}

section Classes

variable {cookieKey : Option TcpCookieKey}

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
local notation "CTX" => Ctx mem laws config key cookieKey s s' cs l h now at_ c c2 c' init inc rs net bts arv
  m sg bytes netR decoded sack sack_len ce ack tv

set_option hygiene false in
local notation "OUT" => Out mem laws config key cookieKey s' l at_ c c' inc net bts arv m sg ack tv

set_option hygiene false in
local notation "X" => xOf c bts arv sg ack tv

set_option hygiene false in
local notation "NM" => slotRecordId at_ c

/-- Class S: SND.UNA = ISS (CLOSING entered from SYN-RECEIVED; the ACK of our SYN). -/
theorem classS_out [noCookie : NoCookieKey cookieKey] (H : CTX) (hS : ClassS c c2 sg ack) :
    ∃ optCong emit rr, OUT (rttOf c sg.stamps ack tv) optCong emit rr :=
  TcpLayerTopCloseArriveClosingGoClassS.classS_any_out H hS

/-- Class B, an ACK of nothing new (SEG.ACK ≤ SND.UNA) in fast recovery. -/
theorem classB_nonadv_out [noCookie : NoCookieKey cookieKey] (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hf : c.congestion.recovery = .Fast) (hle : ack.val ≤ c.send.una.val) :
    ∃ optCong emit rr, OUT (rttOf c sg.stamps ack tv) optCong emit rr :=
  TcpLayerTopCloseArriveClosingGoClassBNonadv.classB_nonadv_out H hiu hf hle

/-- An advancing ACK that takes the SACK entry (`advEntered`: from outside fast recovery, class C,
or after a full ACK in it, class B); `rr` is the entry's loss reaction `entryReaction`. -/
theorem entry_out [noCookie : NoCookieKey cookieKey] (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hadv : c.send.una.val < ack.val) (hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack)
    (hsack : SackArg c decoded sack sack_len) :
    ∃ optCong emit rr, OUT (rttOf c sg.stamps ack tv) optCong emit rr :=
  TcpLayerTopCloseArriveClosingGoEntry.entry_out H hiu hadv hent hsack

/-- Class C: an advancing ACK entering fast recovery (the SACK entry). -/
theorem classC_out [noCookie : NoCookieKey cookieKey] (H : CTX) (hC : ClassC c c2 sg ack) (hsack : SackArg c decoded sack sack_len) :
    ∃ optCong emit rr, OUT (rttOf c sg.stamps ack tv) optCong emit rr :=
  entry_out H hC.1 hC.2.2.2 ⟨hC.2.2.1, fun h0 => hC.2.1 h0.1⟩ hsack

/-- Class B: in fast recovery, by the ACK: advancing without a SACK entry (`classB_adv_out`; an
ECN-Echo is no cut in fast recovery, `not_eceCut_of_fast`), advancing into a SACK entry after a
full ACK (`entry_out`), or of nothing new (`classB_nonadv_out`). -/
theorem classB_out [noCookie : NoCookieKey cookieKey] (H : CTX) (hB : ClassB c c2 sg ack) (hsack : SackArg c decoded sack sack_len) :
    ∃ optCong emit rr, OUT (rttOf c sg.stamps ack tv) optCong emit rr := by
  by_cases hadv : c.send.una.val < ack.val
  · by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
    · exact entry_out H hB.1 hadv hent hsack
    have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
    exact classB_adv_out H hB.1 (close_go_retransmit_armed H) hB.2 hadv hent
      (TcpLayerTopReducedWindowCut.not_eceCut_of_fast H.recs.2.1 hft hB.2)
  · exact classB_nonadv_out H hB.1 hB.2 (Nat.le_of_not_lt hadv)

/-- Class E3: an ACK of nothing new entering fast recovery, at the third duplicate ACK or at a
SACK entry. -/
theorem classE3_out [noCookie : NoCookieKey cookieKey] (H : CTX) (hE3 : ClassE3 c c2 sg ack) (hsack : SackArg c decoded sack sack_len) :
    ∃ optCong emit rr, OUT (rttOf c sg.stamps ack tv) optCong emit rr := by
  rcases Classical.em (Third c sg ack) with hT | hT
  · exact classE3_third_out H hE3 hT (close_go_retransmit_armed H)
  · exact classE3_sack_out H hE3 hT hsack (close_go_retransmit_armed H)

/-- Class D: the ECN-Echo cut outside fast recovery. -/
theorem classD_out [noCookie : NoCookieKey cookieKey] (H : CTX) (hD : ClassD c c2 sg ack) :
    ∃ optCong emit rr, OUT (rttOf c sg.stamps ack tv) optCong emit rr :=
  TcpLayerTopCloseArriveClosingGoClassD.classD_out H hD

/-! ### The case split -/

/-- **`Out` by ACK class** on a CLOSE-WAIT, CLOSING or LAST-ACK row (see the module comment). -/
theorem out_holds [noCookie : NoCookieKey cookieKey] (H : CTX) (hsack : SackArg c decoded sack sack_len) : ∃ optCong emit rr, OUT (rttOf c sg.stamps ack tv) optCong emit rr := by
  by_cases hS : c.send.una = c.send.iss
  · exact classS_out H hS
  have hiu : c.send.iss.val < c.send.una.val := by
    have h0 := H.env.iss_le_una
    have h1 : c.send.una.val ≠ c.send.iss.val := fun h2 => hS (UScalar.eq_of_val_eq h2)
    omega
  by_cases hB : c.congestion.recovery = .Fast
  · exact classB_out H ⟨hiu, hB⟩ hsack
  by_cases hent : c2.congestion.recovery = .Fast
  · by_cases hadv : c.send.una.val < ack.val
    · exact classC_out H ⟨hiu, hB, hent, hadv⟩ hsack
    · exact classE3_out H ⟨hiu, hB, hent, hadv⟩ hsack
  by_cases hD : eceCut c sg
  · exact classD_out H ⟨hiu, hB, hent, hD⟩
  rcases Nat.lt_trichotomy c.send.una.val ack.val with hlt | heq | hgt
  · exact classA_out H ⟨hiu, hB, hent, hD, hlt⟩ (close_go_retransmit_armed H)
  · exact classE_out H ⟨hiu, hB, hent, hD, heq.symm⟩ (close_go_retransmit_armed H)
  · exact classF_out H ⟨hiu, hB, hent, hD, hgt⟩ (close_go_retransmit_armed H)

/-- **The whole CLOSE-WAIT arm of `other_go`** (the part `CloseWaitClassSlice` leaves: SND.UNA =
ISS, the SACK entries, the ECN-Echo cut, fast recovery on an ACK of nothing new or with a cut,
CUBIC congestion-avoidance growth): `ProcOut` from `out_holds` by `procOut_of_out`. -/
theorem closeWait_procOut_all [noCookie : NoCookieKey cookieKey] (H : CTX) (hsack : SackArg c decoded sack sack_len) :
    ∃ ceHon q samp rest inc' urg,
      TcpLayerTopDataGeneralGo.ProcOut mem laws config key cookieKey s' cs l
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc
        (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨_, _, _, hout⟩ := out_holds H hsack
  exact procOut_of_out H hout

end Classes

/-! ## `CloseGoInputs` -/

/-- **`CloseGoInputs`** by ACK class (`out_holds`). -/
theorem closeGoInputs_holds [noCookie : NoCookieKey cookieKey] : (TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs cookieKey) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs net bts arv m sg
    bytes netR decoded sack sack_len ce
    hrel hR hRowsP hNB hDue hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hnc hce
    hce_back hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hingress hact hgo hrun hclk howed hstart
    hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat hsack ack tv hlift htv
  have H : Ctx mem laws config key cookieKey s s' cs l h now at_ c c2 c' init inc rs net bts arv m sg bytes
      netR decoded sack sack_len ce ack tv :=
    ⟨hrel, hR, hRowsP.1, hNB, hDue, hslot, Or.inr hst, hcs_nm, hmatch0,
      (hRowsP.2 at_ c hslot).last inc (by rw [hcs_nm]; simp), env, hnow, hrecv, hdec, hsg, hbts,
      hrep, hdisc, hnc, hce, hce_back, hnet, hloc, hdst, hsrc, hret, hv1, hv2, hrst, hsyn, hack, hingress,
      hact, hgo, hrun, hclk, howed, hstart, hlen, hkey, hturn, hrepo, hadvo, hdm, hda, hcnt, hother,
      hat, hlift, htv⟩
  obtain ⟨optCong, emit, rr, hout⟩ := out_holds H hsack
  exact ⟨_, optCong, emit, rr, rfl, hout⟩

end TcpLayerTopCloseArriveClosingGoInputs
