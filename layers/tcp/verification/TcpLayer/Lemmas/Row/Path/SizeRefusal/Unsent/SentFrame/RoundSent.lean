import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import FictionetLayerTcp.Groups.output_round_sent

/-! # `output::round_sent` keeps the path MSS

It neither reads nor writes `path_mss` of the cold send state it is given.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

theorem round_sent_path (pm : U64) (cold : conn.SendCold) (rtt : fictionet_core.rtt.Tcp)
    (m : Option U64) (start now : U64) :
    output.round_sent (setCold pm cold) rtt m start now =
      setCold pm <$> output.round_sent cold rtt m start now := by
  unfold output.round_sent
  repeat path_sim pm

theorem round_sent_sim {pm : U64} {x y : conn.SendCold} {rtt : fictionet_core.rtt.Tcp}
    {m : Option U64} {start now : U64} (h : x = setCold pm y) :
    output.round_sent x rtt m start now = setCold pm <$> output.round_sent y rtt m start now := by
  subst h
  exact round_sent_path pm y rtt m start now

macro_rules
  | `(tactic| path_call) => `(tactic| exact round_sent_sim rfl)

end TcpLayerSentFrame
