import TcpLayer.Lemmas.Handshake.Cookie.Probe.Ctx
import TcpLayer.Lemmas.Handshake.Cookie.Host.IncOk
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Helpers
import TcpLayer.Lemmas.Frame.Fields

/-!
# The row after a seated window probe meets `RowMatchesInc.karn_sync`

`RowMatchesInc.karn_sync`, second clause: without Timestamps and with Karn's
timer off, every octet of a segment sent once and still outstanding was
followed by an RTT sample or a loss signal on the log (RFC 6298 §3), except
the <SYN> of a cookie incarnation's rebuilt <SYN,ACK> (`RttPerRttOkWith
cookie`, DEVIATIONS 5). After a seated window probe (RFC 4987 §3.6 with
RFC 9293 §3.10.7.4) the row is the seated row owing the <ACK> (`NonProcRow`):
its Karn timer is off, and the log's one send is the rebuilt <SYN,ACK>, a
<SYN> of an incarnation with rebuilt events. So the first clause is empty and
the second exempts the one send: `probe_karn_sync`. The counterpart of
`TcpLayerCookieSeatedPremises.seat_karn_sync` with the probe's entry.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerCookieSeatedPremises TcpLayerCookieShape

set_option autoImplicit false

namespace TcpLayerCookieProbe

variable {M Bf Rn Rw Ow : Type}

/-- **The row after a seated window probe meets `karn_sync`** against the
probe's log, for any call log and record name. -/
theorem probe_karn_sync {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {deviceMtu : Aeneas.Std.U32} {s0 : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32}
    {accepted : conn.Conn Bf Rn} {free : U64} {seatedRow : conn.Conn Bf Rn} {sent : U64} {nm : Nat}
    {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address}
    {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx} {ym : RecvMore}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {c' : conn.Conn Bf Rn}
    (ctx : ProbeCtx mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
      free seatedRow sent nm inc net tag localMss p a r rm s sm y bytes sack sackLen ce c')
    (l' : List (CallsEv Msg)) (nm' : Nat) :
    TcpLayerTopFrame.Fld.karn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (probeOf inc p a r rm s sm y ym) := by
  obtain ⟨run, op, -, -, ack, -⟩ := ctx
  have sh := op.toSeating.shape
  have clean := op.clean.2.2.1
  obtain ⟨start, -, -, heq⟩ := run.closed
  have acc := run.acceptedFacts
  -- the final row is the seated row owing the <ACK>: Karn's timer is off
  have hc' := ack.nonProc.eq
  rw [heq] at hc'
  have hkarn : c'.karn.active = false := by
    rw [hc']; exact (show accepted.karn.active = false from acc.karn)
  -- the log: the listener's entries, the rebuilt pair, the probe
  have hlog : entries (probeOf inc p a r rm s sm y ym).log =
      entries inc.log ++ [.received r rm, .sent s sm, .received y ym] := by
    unfold probeOf
    rw [TcpLayerCookieHost.openInc_entries, List.append_nil]
  have hreb : (probeOf inc p a r rm s sm y ym).own.any Ev.isRebuilt = true :=
    TcpLayerCookieHost.openInc_rebuilt inc p a r rm s sm y ym []
  dsimp only [TcpLayerTopFrame.Fld.holds]
  intro _
  refine And.intro (fun hact => Bool.noConfusion (hkarn.symm.trans hact)) (fun _ _ i s' n _ hget hck => ?_)
  exfalso
  rw [hlog] at hget
  by_cases hlt : i < (entries inc.log).length
  · rw [List.getElem?_append_left hlt] at hget
    have hok := clean _ (List.mem_of_getElem? hget)
    simp [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk] at hok
  · rw [List.getElem?_append_right (by omega)] at hget
    have hj : i - (entries inc.log).length = 0 ∨ i - (entries inc.log).length = 1 ∨
        i - (entries inc.log).length = 2 ∨ 3 ≤ i - (entries inc.log).length := by omega
    rcases hj with e | e | e | e
    · rw [e] at hget; simp at hget
    · rw [e] at hget
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Entry.sent.injEq] at hget
      obtain ⟨rfl, -⟩ := hget
      have hsyn : s.seg.header.flags.syn = true := by rw [sh.s_flags]; rfl
      rw [hreb, hsyn] at hck
      simp at hck
    · rw [e] at hget; simp at hget
    · rw [List.getElem?_eq_none (by simp; omega)] at hget; cases hget

#print axioms probe_karn_sync

end TcpLayerCookieProbe
