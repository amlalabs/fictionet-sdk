import FictionetStack

/-! # The options of a new socket

What a socket the stack has just added has, and what `TcpOptions::new()` and `UdpOptions::new()` return. -/

open Aeneas Aeneas.Std fictionet_stack

set_option autoImplicit false

namespace StackAccept

/-- ACKs wait 10 ms at most, Nagle's algorithm is on, Reno, and everything else is off. -/
def newTcpOptions : sockets.tcp.TcpOptions where
  timeout := none
  keep_alive := none
  ack_delay := some ⟨0#u64, 10000000#u32, by decide⟩
  nagle_enabled := true
  hop_limit := none
  tos := 0#u8
  congestion_control := .Reno
  timestamps := false

/-- The hop limit of the interface, Don't Fragment set where the path allows it, and no IP options. -/
def newUdpOptions : sockets.udp.UdpOptions where
  hop_limit := none
  df_mode := .Want
  ip_options := fictionet_layer_ip.options4.SendOptions.NONE

end StackAccept
