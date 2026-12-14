import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.output_round_sent

/-! # `output::round_sent` preserves the path MSS and IPv6 wait marker -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem round_sent_path (fields : SendFields) (cold : conn.SendCold) (rtt : fictionet_core.rtt.Tcp)
    (m : Option U64) (start now : U64) :
    output.round_sent (SendFields.cold fields cold) rtt m start now =
      SendFields.cold fields <$> output.round_sent cold rtt m start now := by
  unfold output.round_sent
  repeat send_sim fields

theorem round_sent_sim {fields : SendFields} {x y : conn.SendCold} {rtt : fictionet_core.rtt.Tcp}
    {m : Option U64} {start now : U64} (h : x = SendFields.cold fields y) :
    output.round_sent x rtt m start now = SendFields.cold fields <$> output.round_sent y rtt m start now := by
  subst h
  exact round_sent_path fields y rtt m start now

macro_rules
  | `(tactic| send_call $fields) => `(tactic| exact round_sent_sim (fields := $fields) rfl)
  | `(tactic| path_call) => `(tactic| exact round_sent_sim (fields := { pathMss := some _ }) rfl)

end TcpLayerSentFrame
