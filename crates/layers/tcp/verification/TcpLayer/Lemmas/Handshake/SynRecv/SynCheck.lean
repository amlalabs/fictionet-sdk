import TcpProtoSpec

/-! # Which SYN reaches the ACK processing in SYN-RECEIVED (`TcpLayerTopHandshakeSynRecvSynCheck`)

RFC 9293 section 3.10.7.4: the checks are made after "trimming off any portions that lie
outside the window (including SYN and FIN)". A SYN in the window ends a passive SYN-RECEIVED
in the fourth check ("return this connection to the LISTEN state"), and with RFC 5961 every
SYN on another connection gets a challenge ACK. So a non-RST segment with <SYN> is processed
only when the connection goes back to LISTEN on a SYN (`relistens`), its SYN is before the
window, and it has an ACK (fifth check: "if the ACK bit is off, drop the segment").

* `synced_syn_process`: this for `SyncedActionOk`;
* `actionOk_synRecv_syn_process`: this for `ActionOk` on a SYN-RECEIVED log.

Statements about `rfc/tcp` only.
-/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvSynCheck

/-- With the RFC 5961 SYN mitigation, `SyncedActionOk` processes a non-RST segment with <SYN>
only when its SYN is before the window of a connection that goes back to LISTEN on one, and it
has an ACK. -/
theorem synced_syn_process (cfg : LocalConfig) (h5961 : cfg.rfc5961Syn = true)
    (a : Agreed) (p : List Event) (x : Rx)
    (hs : SyncedActionOk cfg a p x .process)
    (hsyn : x.seg.header.flags.syn = true) (hrst : x.seg.header.flags.rst = false) :
    relistens a p = true ∧ synInWindow a p x = false ∧ x.seg.header.flags.ack = true := by
  dsimp only [SyncedActionOk] at hs
  split at hs
  · rename_i hr
    exact absurd (hrst.symm.trans hr) Bool.false_ne_true
  · split at hs
    · unfold ChallengeOk at hs
      rcases hs with hs | ⟨_, _, hs⟩ <;> cases hs
    · rename_i h1
      split at hs
      · split at hs <;> cases hs
      split at hs
      · split at hs <;> cases hs
      · rename_i h2
        split at hs
        · cases hs
        · rename_i h3
          refine ⟨?_, ?_, by simpa using h3⟩
          · cases hpr : relistens a p with
            | true => rfl
            | false => exact absurd ⟨hsyn, hpr, h5961⟩ h1
          · cases hw : synInWindow a p x with
            | false => rfl
            | true => exact absurd ⟨hsyn, hw⟩ h2

/-- `synced_syn_process` for `ActionOk` on a SYN-RECEIVED log (not TIME-WAIT). -/
theorem actionOk_synRecv_syn_process {net : TcpProtoSpec.Network} (cfg : LocalConfig)
    (h5961 : cfg.rfc5961Syn = true) (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synReceived) (htw : timeWait a p = false)
    (h : ActionOk net cfg a p x) (hp : x.d.action = .process)
    (hsyn : x.seg.header.flags.syn = true) (hrst : x.seg.header.flags.rst = false) :
    x.d.inWindow = true ∧ relistens a p = true ∧ synInWindow a p x = false ∧
      x.seg.header.flags.ack = true := by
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
        split at h <;> cases h
      · split at h
        · rw [hp] at h; cases h
        · split at h
          · rename_i hr
            exact absurd (hrst.symm.trans hr.1) Bool.false_ne_true
          · split at h
            · rename_i inWindow
              rw [hp] at h
              exact ⟨inWindow, synced_syn_process cfg h5961 a p x h hsyn hrst⟩
            · split at h
              · rename_i hz
                exact absurd (hz.2.1.symm.trans hsyn) Bool.false_ne_true
              · rcases h with h | ⟨_, _, _, _, h⟩ | ⟨_, hz, _⟩
                · rw [hp, hrst] at h
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  split at h <;> cases h
                · unfold ChallengeOk at h
                  rcases h with h | ⟨_, _, h⟩ <;> rw [hp] at h <;> cases h
                · exact absurd (hz.symm.trans hsyn) Bool.false_ne_true

#print axioms synced_syn_process
#print axioms actionOk_synRecv_syn_process

end TcpLayerTopHandshakeSynRecvSynCheck
