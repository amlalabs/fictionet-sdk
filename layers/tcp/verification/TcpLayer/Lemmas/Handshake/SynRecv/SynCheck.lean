import TcpProtoSpec

/-! # No SYN reaches the ACK processing in SYN-RECEIVED (`TcpLayerTopHandshakeSynRecvSynCheck`)

RFC 9293 section 3.10.7.4, fourth check, SYN-RECEIVED STATE: "If the
connection was initiated with a passive OPEN, then return this connection to
the LISTEN state and return. Otherwise, handle per the directions for
synchronized states below." Synchronized states, with RFC 5961: "If the SYN
bit is set, irrespective of the sequence number, TCP endpoints MUST send a
'challenge ACK' to the remote peer ... After sending the acknowledgment, TCP
implementations MUST drop the unacceptable segment and stop processing
further."

So on a SYN-RECEIVED log (not TIME-WAIT), with the RFC 5961 SYN mitigation
on, `ActionOk` never allows `.process` for a non-RST segment with <SYN>:

* `synced_syn_ne_process`: `SyncedActionOk` answers LISTEN (`relistens`:
  passive and not closed by the user) or a challenge ACK, never `.process`;
* `actionOk_synRecv_syn_ne_process`: so does `ActionOk`, whose other
  branches (PAWS, missing TSopt, outside the window) answer an ACK or a drop.

Statements about `rfc/tcp` only.
-/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvSynCheck

/-- `SyncedActionOk` with the RFC 5961 SYN mitigation never processes a
non-RST segment with <SYN> (fourth check). -/
theorem synced_syn_ne_process (cfg : LocalConfig) (h5961 : cfg.rfc5961Syn = true)
    (a : Agreed) (p : List Event) (x : Rx) (act : RxAction)
    (hs : SyncedActionOk cfg a p x act)
    (hsyn : x.seg.header.flags.syn = true) (hrst : x.seg.header.flags.rst = false) :
    act ≠ .process := by
  dsimp only [SyncedActionOk] at hs
  split at hs
  · rename_i hr
    exact absurd (hrst.symm.trans hr) Bool.false_ne_true
  · split at hs
    · unfold ChallengeOk at hs
      rcases hs with hs | ⟨_, _, hs⟩ <;> subst hs <;> intro hh <;> cases hh
    · rename_i h1
      split at hs
      · subst hs
        split <;> intro hh <;> cases hh
      · rename_i h2
        exfalso
        cases hpr : relistens a p
        · exact h1 ⟨hsyn, hpr, h5961⟩
        · exact h2 ⟨hsyn, Or.inl hpr⟩

/-- `ActionOk` on a SYN-RECEIVED log (not TIME-WAIT), with the RFC 5961 SYN
mitigation, never processes a non-RST segment with <SYN>. -/
theorem actionOk_synRecv_syn_ne_process (cfg : LocalConfig) (h5961 : cfg.rfc5961Syn = true)
    (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synReceived) (htw : timeWait a p = false)
    (h : ActionOk cfg a p x)
    (hsyn : x.seg.header.flags.syn = true) (hrst : x.seg.header.flags.rst = false) :
    x.d.action ≠ .process := by
  intro hp
  unfold ActionOk at h
  dsimp only at h
  split at h
  · rename_i hc
    simp [hrst] at hc
  · rw [hph] at h
    dsimp only at h
    rcases h with ⟨htw', -⟩ | h
    · rw [htw] at htw'
      cases htw'
    · split at h
      · rw [hp] at h
        generalize ((x.seg.header.flags.syn && Phase.synReceived == Phase.synchronized && !timeWait a p ||
          List.isEmpty x.seg.data && !x.seg.header.flags.syn && !x.seg.header.flags.fin) &&
          invalidAckPaced cfg a p x.t) = b at h
        cases b <;> cases h
      · split at h
        · rw [hp] at h; cases h
        · split at h
          · rename_i hr
            exact absurd (hrst.symm.trans hr.1) Bool.false_ne_true
          · split at h
            · exact synced_syn_ne_process cfg h5961 a p x _ h hsyn hrst hp
            · split at h
              · rename_i hz
                exact absurd (hz.2.1.symm.trans hsyn) Bool.false_ne_true
              · rcases h with h | ⟨_, _, _, _, h⟩ | ⟨_, hz, _⟩
                · rw [hp, hrst] at h
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  generalize ((x.seg.header.flags.syn && Phase.synReceived == Phase.synchronized && !timeWait a p ||
                    List.isEmpty x.seg.data && !x.seg.header.flags.syn && !x.seg.header.flags.fin) &&
                    invalidAckPaced cfg a p x.t) = b at h
                  cases b <;> cases h
                · unfold ChallengeOk at h
                  rcases h with h | ⟨_, _, h⟩ <;> rw [hp] at h <;> cases h
                · exact absurd (hz.symm.trans hsyn) Bool.false_ne_true

#print axioms synced_syn_ne_process
#print axioms actionOk_synRecv_syn_ne_process

end TcpLayerTopHandshakeSynRecvSynCheck
