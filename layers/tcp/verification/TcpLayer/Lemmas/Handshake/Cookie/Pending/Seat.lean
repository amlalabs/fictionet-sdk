import TcpLayer.Lemmas.Handshake.Cookie.Compose.Hyps
import TcpLayer.Lemmas.Handshake.Cookie.Host.IncOk
import TcpLayer.Lemmas.Handshake.Cookie.Pending.Open
import TcpLayer.Lemmas.Handshake.Cookie.Pending.Urgent

/-!
# The final record of a seated cookie confirmation owes nothing pending

RFC 4987 §3.6 with RFC 9293 §3.10.7.4: one `take_general` seats the
connection a cookie <ACK> confirms on a LISTEN row and gives the seated
SYN-RECEIVED row the <ACK>. The record's final log (`openOf`) is the
listener's log, the rebuilt <SYN> and <SYN,ACK>, the <ACK> and its reactions
(`cookieEs`: the urgent report the run queued, if any, and the first
congestion record). It carries rebuilt entries, so its cookie flag is `true`.

`seatPendingHyp`: `SeatPendingHyp`, over every composed context. It is
`TcpLayerCookiePending.cookie_open_noPending` with the record's side
(`Opening`: listener entries, the rebuilt <SYN> and the <ACK> taken, the
rebuilt <SYN,ACK> a <SYN>) and the urgent report the go step queues
whenever one is owed (`seated_urgent_owed`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerCookieSeatedPremises TcpLayerCookieShape TcpLayerCookieCompose

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookiePending

/-- The <ACK>'s reactions are reports and congestion records. -/
theorem cookieEs_react {Message : Type} (t : Nat) (optUrg : Option Nat) (cv : CongestionVars) :
    ∀ e ∈ (TcpLayerCookieHost2.cookieEs t optUrg cv : List (Entry Message)),
      (∃ t rep, e = .report t rep) ∨ ∃ t cv, e = .congestion t cv := by
  intro e he
  simp only [TcpLayerCookieHost2.cookieEs, List.mem_append, List.mem_singleton] at he
  rcases he with he | rfl
  · cases optUrg with
    | none => simp [TcpLayerTopDataProcBurst.optEntry] at he
    | some n =>
      simp only [TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at he
      exact Or.inl ⟨_, _, he⟩
  · exact Or.inr ⟨_, _, rfl⟩

/-- **The final record owes nothing pending**, over every composed context. -/
theorem seatPendingHyp : SeatPendingHyp := by
  intro M Bf Rn Rw Ow mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
    free seatedRow sent nm inc net tag localMss p a r rm s sm y bytes sack sackLen ce reply c' ym ctx
  have op := ctx.op
  have sh := op.shape
  have notReopened : inc.start.isReopened = false := by
    rcases op.start with h | h <;> rw [h] <;> rfl
  have clean : ∀ e ∈ entries inc.log, TcpLayerCookieTrace.ListenEntry e := fun e he =>
    TcpLayerCookieTrace.listenEntry_of_listenEntryOk (op.clean.2.2.1 e he)
  have urgent := seated_urgent_owed ctx.run op ctx.localPort ctx.ack.bits ctx.ack.fit ctx.ack.run
    ctx.ack.rcvNxt
  unfold SeatNoPending openOf
  rw [TcpLayerCookieHost.openInc_entries, TcpLayerCookieHost.openInc_rebuilt]
  show NoPendingEndpointObligations tcpEndpointConfig a _ inc.start.isReopened true
  rw [notReopened]
  rw [show ∀ (L es : List (Entry Msg)) (A B C : Entry Msg),
      L ++ [A, B, C] ++ es = L ++ [A, B] ++ C :: es from fun _ _ _ _ _ => by simp]
  refine cookie_open_noPending tcpEndpointConfig a (entries inc.log) r rm s sm y ym _ false clean
    op.synTaken op.ackTaken (TcpLayerCookieTrace.s_syn sh) (cookieEs_react _ _ _) ?_
  intro hph hfin uOff hu hlt hmatch
  obtain ⟨n, hn, hneq⟩ := urgent hph hfin uOff hu hlt hmatch
  refine ⟨y.t, n, ?_, hneq⟩
  rw [hn]
  simp [TcpLayerCookieHost2.cookieEs, TcpLayerTopDataProcBurst.optEntry]

#print axioms seatPendingHyp

end TcpLayerCookiePending
