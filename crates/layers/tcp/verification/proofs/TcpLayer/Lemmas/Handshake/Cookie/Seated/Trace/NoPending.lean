import TcpLayer.Lemmas.Handshake.Cookie.Seated.Trace.Base
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Trace.ListenEntry

/-!
# A seated cookie connection owes nothing at the end of its log

The log of a record seated from a SYN cookie (RFC 4987 §3.6) is its log in
LISTEN `tr`, then the rebuilt <SYN> `r` and the rebuilt <SYN,ACK> `s`. It
leaves no endpoint obligation pending (`NoPendingEndpointObligations`): `tr`
holds only listener entries, `r` was taken and does not synchronize the
connection, no loss was detected, and nothing follows the <SYN,ACK> that
could owe an RTT sample.
-/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerCookieTrace

/-- After the peer's <SYN> alone the connection is not synchronized: no SYN
of ours is acknowledged and no FIN sent. -/
theorem phase_r_ne_synchronized (a : Agreed) (r : Rx) : phase a [.received r] ≠ .synchronized := by
  have hf : ourFinSeq [Event.received r] = none := by simp [ourFinSeq, txs, Event.tx?]
  unfold phase
  rw [established_r, hf]
  simp only [Bool.false_or, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  split <;> (try split) <;> simp

/-- **A seated cookie connection owes nothing pending.** A record in LISTEN
whose log `tr` holds only entries its LISTEN clauses allow, seated by a taken
<SYN> `r` and the <SYN,ACK> `s`, leaves no endpoint obligation pending. -/
theorem cookie_seat_noPending {Message : Type} (cfg : EndpointConfig) (a : Agreed)
    (bound : fictionet_layer_tcp.conn.Bound) (tr : List (Entry Message))
    (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore)
    (clean : ∀ e ∈ tr, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e)
    (synTaken : r.d.action = .process) :
    NoPendingEndpointObligations cfg a (tr ++ [.received r rm, .sent s sm]) false := by
  have lc : ∀ e ∈ tr, ListenEntry e := fun e member => listenEntry_of_listenEntryOk (clean e member)
  refine ⟨fun i x m h hreset => ?_, fun i t c h => ?_, fun i x m h _ => ?_, fun i t e h => ?_,
    fun i t h => ?_, fun i t h => ?_, fun i t h => ?_, fun i t z h => ?_, fun i x m h hrep => ?_, fun i t z h => ?_,
    fun i j s' n x m hij hs hx => ?_, fun i t h => ?_, fun i t h => ?_⟩
  · rcases get2 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
    · exact absurd (listen_get lc hp) (by simp [ListenEntry])
    · cases hp
      rw [synTaken] at hreset
      cases hreset
    · cases hp
  · split2 h using lc
  · rcases get2 h with ⟨_, hp⟩ | ⟨rfl, hp⟩ | ⟨_, hp⟩
    · exact absurd (listen_get lc hp) (by simp [ListenEntry])
    · cases hp
      intro p hph
      simp only [p, take2_a, proj_listen lc, List.nil_append] at hph
      exact absurd hph (phase_r_ne_synchronized a r)
    · cases hp
  · split2 h using lc
  · split2 h using lc
  · split2 h using lc
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> split2 h using lc
  · split2 h using lc
  · rw [repairs_false a _ x (noLoss_take2 lc r rm s sm i)] at hrep
    cases hrep
  · split2 h using lc
  · rcases get2 hs with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨hi, hp⟩
    · exact absurd (listen_get lc hp) (by simp [ListenEntry])
    · cases hp
    · rcases get2 hx with ⟨hj, _⟩ | ⟨hj, _⟩ | ⟨hj, _⟩ <;> omega
  · rcases h with h | h <;> split2 h using lc
  · split2 h using lc

end TcpLayerCookieTrace

#print axioms TcpLayerCookieTrace.cookie_seat_noPending
