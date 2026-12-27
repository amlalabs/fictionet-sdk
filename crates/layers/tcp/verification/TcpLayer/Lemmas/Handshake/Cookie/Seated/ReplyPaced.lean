import TcpLayer.Lemmas.Data.General.Rx

/-! # A row that never paced a reply paces none now

`rxReplyPaced` reads the time of the last paced reply. On a row where it was
never set (`seq.FAR`), as on the row a cookie ACK seats, no reply is withheld. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopDataGeneralRx

set_option autoImplicit false

namespace TcpLayerCookieReplyPaced

theorem rxReplyPaced_never {B E : Type} {c : conn.Conn B E}
    (never : c.incarnation.recv_cold.invalid_ack_at = seq.FAR) (clock : c.now.val < seq.FAR.val)
    (s : Segment) (act : RxAction) : rxReplyPaced c s act = false := by
  have open_ : TcpEffect.invalidAckWithinPace c = false := by
    unfold TcpEffect.invalidAckWithinPace
    rw [never]
    exact decide_eq_false (fun paced => absurd paced.1 (Nat.not_le.mpr clock))
  unfold rxReplyPaced
  rw [open_, Bool.and_false]

#print axioms rxReplyPaced_never

end TcpLayerCookieReplyPaced
