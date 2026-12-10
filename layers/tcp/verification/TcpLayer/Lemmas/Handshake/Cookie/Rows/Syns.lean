import TcpLayer.Lemmas.Handshake.Cookie.TraceFacts
import TcpLayer.Lemmas.Handshake.Cookie.Host.IncOk
import TcpLayer.Lemmas.Handshake.Cookie.Host2.React

/-!
# The opened record's log clauses that `RowsInv` reads per record

RFC 4987 §3.6: a record in LISTEN that takes a confirming <ACK> `y` opens
with the rebuilt <SYN> `r` and the rebuilt <SYN,ACK> `s`; its last log
becomes `openInc` (`TcpLayerCookieShape`), whose protocol log is
`[r, s, y]` (the reactions `cookieEs` project to no protocol event).

* `openInc_proto_cookie`: that protocol log;
* `ourSyns_rsy`, `peerSyns_rsy`: one SYN of ours (`s`), one of the peer's
  (`r`): `y` carries no SYN;
* `openInc_syns_ws`: the `all_syns_ws` clause of `RowsInv` for the opened
  log (every two SYNs of a side agree on Window Scale, as there is one).
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerCookieShape TcpLayerCookieTrace

set_option autoImplicit false

namespace TcpLayerCookieRows

open TcpLayerTopInv

variable {r : Rx} {s : Tx} {y : Rx}

/-- The opened log's protocol log: the rebuilt <SYN>, the rebuilt
<SYN,ACK> and the <ACK>, after the listener's empty protocol log. -/
theorem openInc_proto_cookie {inc : Inc Msg} {p : Pair Address} {a : Agreed} {rm : RecvMore}
    {sm : SendMore} {ym : RecvMore} {optUrg : Option Nat} {cv : CongestionVars}
    (hproto : inc.proto = []) :
    (openInc inc p a r rm s sm y ym (TcpLayerCookieHost2.cookieEs y.t optUrg cv)).proto =
      [.received r, .sent s, .received y] := by
  show proj (entries (openInc inc p a r rm s sm y ym (TcpLayerCookieHost2.cookieEs y.t optUrg cv)).log) = _
  rw [TcpLayerCookieHost.openInc_entries, Uniq.proj_append, Uniq.proj_append,
    show proj (TcpLayerCookieHost2.cookieEs y.t optUrg cv : List (Entry Msg)) = [] by cases optUrg <;> rfl,
    show proj (entries inc.log) = inc.proto from rfl, hproto]
  rfl

theorem ourSyns_rsy (sh : Shape r s y) :
    ourSyns [Event.received r, .sent s, .received y] = [s.seg] := by
  have htxs : txs [Event.received r, .sent s, .received y] = [s] := rfl
  simp [ourSyns, htxs, Segment.isSyn, sh.s_flags, Cookie.synAckOnly]

theorem peerSyns_rsy (sh : Shape r s y) :
    peerSyns [Event.received r, .sent s, .received y] = [r.seg] := by
  have hrxs : rxs [Event.received r, .sent s, .received y] = [r, y] := rfl
  simp [peerSyns, hrxs, withPrefix_rsy, r_isInitialSyn sh, sh.r_taken, Segment.isSynAck,
    sh.r_flags, Cookie.synOnly, sh.y_syn]

/-- The `all_syns_ws` clause of `RowsInv` for the log `[r, s, y]`. -/
theorem syns_ws_rsy (sh : Shape r s y) :
    (∀ s1 ∈ ourSyns [Event.received r, .sent s, .received y],
      ∀ s2 ∈ ourSyns [Event.received r, .sent s, .received y],
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
    (∀ s1 ∈ peerSyns [Event.received r, .sent s, .received y],
      ∀ s2 ∈ peerSyns [Event.received r, .sent s, .received y],
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
  rw [ourSyns_rsy sh, peerSyns_rsy sh]
  refine ⟨?_, ?_⟩ <;>
  · intro s1 h1 s2 h2
    rw [List.mem_singleton] at h1 h2
    rw [h1, h2]

end TcpLayerCookieRows
