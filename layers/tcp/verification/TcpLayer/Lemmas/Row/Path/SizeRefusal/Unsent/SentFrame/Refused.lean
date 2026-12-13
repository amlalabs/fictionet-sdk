import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt

/-! # A refusal after `Conn::sent` keeps the path MSS

`refused_after_sent` (native `layers/tcp/src/output.rs`) moves the send
cursor and the persist timer; it neither reads nor writes
`send_cold.path_mss`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem unsentAfterSent_path {B E : Type} (occ : Bool) (pm : U64) (c : conn.Conn B E) :
    TcpLayerTopTimersBurst.unsentAfterSent occ (setPath pm c) =
      setPath pm (TcpLayerTopTimersBurst.unsentAfterSent occ c) := rfl

theorem refused_after_sent_path {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (c : conn.Conn B E) (plan : output.Plan) :
    output.Conn.refused_after_sent iR iM eR eM (setPath pm c) plan =
      setPath pm <$> output.Conn.refused_after_sent iR iM eR eM c plan := by
  rw [TcpLayerTopTimersBurst.refused_after_sent_eq, TcpLayerTopTimersBurst.refused_after_sent_eq,
    map_ok', unsentAfterSent_path]

end TcpLayerSentFrame
