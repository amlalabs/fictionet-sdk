import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpProtoSpec.SendStream

/-! # No keep-alive before our SYN is acknowledged -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopRowReads

/-- No keep-alive is counted on a log whose SYN is unacknowledged: `keepAliveForm` needs our SYN
acknowledged. -/
theorem keepAlivesUnanswered_of_synAcked_false {M : Type} (a : Agreed) (tr : List (Entry M))
    (unacked : (sndState a (proj tr)).synAcked = false) : keepAlivesUnanswered a tr = 0 := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton tr e ih =>
    have before : (sndState a (proj tr)).synAcked = false := by
      cases h : (sndState a (proj tr)).synAcked
      · rfl
      · rw [TcpLayerTopDataRfc.proj_append, SendStream.sndState_synAcked_append a _ _ h] at unacked
        cases unacked
    unfold keepAlivesUnanswered at ih ⊢
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, ih before]
    cases e <;> simp [keepAliveForm, before]

/-- No keep-alive waits for an answer on such a log. -/
theorem lastKeepAliveTime_of_synAcked_false {M : Type} (a : Agreed) (tr : List (Entry M))
    (unacked : (sndState a (proj tr)).synAcked = false) : lastKeepAliveTime a tr = none := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton tr e ih =>
    have before : (sndState a (proj tr)).synAcked = false := by
      cases h : (sndState a (proj tr)).synAcked
      · rfl
      · rw [TcpLayerTopDataRfc.proj_append, SendStream.sndState_synAcked_append a _ _ h] at unacked
        cases unacked
    unfold lastKeepAliveTime at ih ⊢
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, ih before]
    cases e <;> simp [keepAliveForm, before]

end TcpLayerTopRowReads
