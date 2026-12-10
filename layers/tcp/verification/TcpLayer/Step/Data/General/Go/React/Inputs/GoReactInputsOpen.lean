import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.General.Go.Ack.Inputs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AdvOpenCongestion
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoReactInputs

variable {cookieKey : Option TcpCookieKey}

open TcpLayerTopDataGeneralGo
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactionStep_nil)
open TcpLayerTopDataGeneralGoAckInputs (old_ack_deadlines)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk)
open TcpLayerTopDataGeneralGoAdvCong (OpenAck headEs AdvReactionRest adv_reaction_ok_open)

section Reactions

variable {cookieKey : Option TcpCookieKey}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- An advancing ACK at ISS sees a sent but still unacknowledged SYN
in the old log. -/
theorem not_established_of_initial_adv_ack
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    {ack : U64}
    (matched : RowMatchesInc lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (initial : row.send.una = row.send.iss)
    (advances : row.send.una.val < ack.val) (within : ack.val ≤ row.send.max.val) :
    established inc.agreed inc.proto = false := by
  have sent : row.send.iss.val < row.send.max.val := by
    rw [← initial]
    exact advances.trans_le within
  have synAcked := (matched.snd_sync four sent).2.2.2.1
  unfold established
  rw [synAcked, initial]
  simp

variable {M Bf Rn Rw Ow : Type}

/-- **Both kinds of input together** for the ordinary advancing ACK outside
fast recovery, in the order `goStep_adv`, `CloseGoInputs` and
`SynRecvGoInputs` name them: the old log's ACK deadlines (`hfresh`),
`AdvReactionOk` with the `open_ack` record and no window cut, and no further
reaction with its `Reaction` facts and `ReactionStep`. -/
theorem go_react_inputs_open {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} (net : Network)
    {xOf : List UInt32 → Rx} {m : RecvMore} {optRtt : Option Nat} {nw : congestion.Congestion}
    (hrel : TcpTopRel mem laws config key cookieKey s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (hslot : SlotSome mem s at_ c) (hcl : c.state ≠ .Closed)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnew : ∀ q, acksNew inc.agreed inc.proto (xOf q) = true)
    (hcubic_off : cubicOn (entries inc.log) = false)
    (hopen : OpenAck c.congestion nw c.send.una.val c.send.max.val)
    (hcap : ∀ q (optUrg : Option Nat), c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
        (entries inc.log ++ Entry.received (xOf q) m :: headEs (xOf q).t optRtt optUrg))
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296)
    (hrest : ∀ q (optUrg : Option Nat), AdvReactionRest inc.agreed (entries inc.log) (xOf q) m
      optRtt optUrg ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ (inc.own.any Ev.isRebuilt)) :
    ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r) ∧
    (∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (xOf q) m optRtt optUrg (some ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩) false (inc.own.any Ev.isRebuilt)) ∧
    (∀ e ∈ ([] : List (Entry Msg)), Reaction e ∧ e.time = c.now.val) ∧
    (∀ e ∈ ([] : List (Entry Msg)), e.isRtt = false) ∧
    (∀ tr : List (Entry Msg),
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened tr []) :=
  ⟨old_ack_deadlines hrel hR hRows hslot hcl hcs_nm hmatch0,
    adv_reaction_ok_open_all (tcpLocalConfigOf config.receive_bytes key) net hmatch0 hft hestL hnf
      hnew hcubic_off hopen hcap hU hN hle hspan hrest,
    (no_further_reactions config.receive_bytes key net inc.agreed inc.start.isReopened [] _).1,
    (no_further_reactions config.receive_bytes key net inc.agreed inc.start.isReopened [] 0).2.1,
    fun tr => reactionStep_nil config.receive_bytes key net inc.agreed inc.start.isReopened tr⟩

#print axioms go_react_inputs_open

end Reactions
end TcpLayerTopDataGeneralGoReactInputs
