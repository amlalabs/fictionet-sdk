import FictionetNet
import StackProofs.Acceptance.IpOptions
import StackProofs.Acceptance.NewOptions
import StackProofs.Acceptance.PublicCall

/-! # The settings a socket is opened with

`OptionsMeet` says of `TcpOptions` and `UdpOptions`: a new value has the default the documentation of each
setting names, the same as a socket the stack has just added (`newTcpOptions`, `newUdpOptions`, which the
whole-stack statement names too), each setter sets its own setting and no other, and each getter reads its own.
IPv4 options are the one setting that is checked: `Ipv4Options::new` takes what a datagram may carry and says why
it takes nothing else (`NewIpOptions`), and `bytes` gives the octets with their padding.
What a setting does to a socket is not said here: `OpenCalls.lean` and `SocketCalls.lean` say which call of the
stack takes the value. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackAccept (newTcpOptions newUdpOptions NewIpOptions ipOptionOctets)
open StackGlue.Poll (MadeByNew)
open fictionet_layer_ip.options4 (SendOptions OptionsError)

set_option autoImplicit false

namespace NetAccept

abbrev TcpOptions := sockets.tcp.TcpOptions
abbrev UdpOptions := sockets.udp.UdpOptions
abbrev Wait := Option core.time.Duration

/-- The calls. -/
structure OptionCalls where
  tcp : Result TcpOptions
  timeout : TcpOptions → Wait → Result TcpOptions
  keepAlive : TcpOptions → Wait → Result TcpOptions
  ackDelay : TcpOptions → Wait → Result TcpOptions
  nagle : TcpOptions → Bool → Result TcpOptions
  hopLimit : TcpOptions → Option U8 → Result TcpOptions
  tos : TcpOptions → U8 → Result TcpOptions
  congestionControl : TcpOptions → sockets.tcp.Algorithm → Result TcpOptions
  timestamps : TcpOptions → Bool → Result TcpOptions
  getTimeout : TcpOptions → Result Wait
  getKeepAlive : TcpOptions → Result Wait
  getAckDelay : TcpOptions → Result Wait
  getNagle : TcpOptions → Result Bool
  getHopLimit : TcpOptions → Result (Option U8)
  getTos : TcpOptions → Result U8
  getCongestionControl : TcpOptions → Result sockets.tcp.Algorithm
  getTimestamps : TcpOptions → Result Bool
  udp : Result UdpOptions
  udpHopLimit : UdpOptions → Option U8 → Result UdpOptions
  dfMode : UdpOptions → fictionet_interface_datagrams.DfMode → Result UdpOptions
  ipOptions : UdpOptions → SendOptions → Result UdpOptions
  getUdpHopLimit : UdpOptions → Result (Option U8)
  getDfMode : UdpOptions → Result fictionet_interface_datagrams.DfMode
  getIpOptions : UdpOptions → Result SendOptions
  /-- `Ipv4Options::new`, and `bytes` of what it made. -/
  newIpOptions : Slice U8 → Result (core.result.Result SendOptions OptionsError)
  ipOptionBytes : SendOptions → Result (Slice U8)

/-- The ones that run. -/
def nativeOptions : OptionCalls where
  tcp := sockets.tcp.TcpOptions.new
  timeout := sockets.tcp.TcpOptions.impl.timeout
  keepAlive := sockets.tcp.TcpOptions.impl.keep_alive
  ackDelay := sockets.tcp.TcpOptions.impl.ack_delay
  nagle := sockets.tcp.TcpOptions.nagle
  hopLimit := sockets.tcp.TcpOptions.impl.hop_limit
  tos := sockets.tcp.TcpOptions.impl.tos
  congestionControl := sockets.tcp.TcpOptions.impl.congestion_control
  timestamps := sockets.tcp.TcpOptions.impl.timestamps
  getTimeout := sockets.tcp.TcpOptions.get_timeout
  getKeepAlive := sockets.tcp.TcpOptions.get_keep_alive
  getAckDelay := sockets.tcp.TcpOptions.get_ack_delay
  getNagle := sockets.tcp.TcpOptions.get_nagle
  getHopLimit := sockets.tcp.TcpOptions.get_hop_limit
  getTos := sockets.tcp.TcpOptions.get_tos
  getCongestionControl := sockets.tcp.TcpOptions.get_congestion_control
  getTimestamps := sockets.tcp.TcpOptions.get_timestamps
  udp := sockets.udp.UdpOptions.new
  udpHopLimit := sockets.udp.UdpOptions.impl.hop_limit
  dfMode := sockets.udp.UdpOptions.impl.df_mode
  ipOptions := sockets.udp.UdpOptions.impl.ip_options
  getUdpHopLimit := sockets.udp.UdpOptions.get_hop_limit
  getDfMode := sockets.udp.UdpOptions.get_df_mode
  getIpOptions := sockets.udp.UdpOptions.get_ip_options
  newIpOptions := SendOptions.new
  ipOptionBytes := SendOptions.bytes

/-- Each call does what its name says, and answers. -/
structure OptionsMeet (calls : OptionCalls) : Prop where
  tcp : calls.tcp = ok newTcpOptions
  timeout : ∀ o wait, calls.timeout o wait = ok { o with timeout := wait }
  keepAlive : ∀ o wait, calls.keepAlive o wait = ok { o with keep_alive := wait }
  ackDelay : ∀ o wait, calls.ackDelay o wait = ok { o with ack_delay := wait }
  nagle : ∀ o on, calls.nagle o on = ok { o with nagle_enabled := on }
  hopLimit : ∀ o hops, calls.hopLimit o hops = ok { o with hop_limit := hops }
  tos : ∀ o tos, calls.tos o tos = ok { o with tos }
  congestionControl : ∀ o algorithm, calls.congestionControl o algorithm = ok { o with congestion_control := algorithm }
  timestamps : ∀ o on, calls.timestamps o on = ok { o with timestamps := on }
  getTimeout : ∀ o, calls.getTimeout o = ok o.timeout
  getKeepAlive : ∀ o, calls.getKeepAlive o = ok o.keep_alive
  getAckDelay : ∀ o, calls.getAckDelay o = ok o.ack_delay
  getNagle : ∀ o, calls.getNagle o = ok o.nagle_enabled
  getHopLimit : ∀ o, calls.getHopLimit o = ok o.hop_limit
  getTos : ∀ o, calls.getTos o = ok o.tos
  getCongestionControl : ∀ o, calls.getCongestionControl o = ok o.congestion_control
  getTimestamps : ∀ o, calls.getTimestamps o = ok o.timestamps
  udp : calls.udp = ok newUdpOptions
  udpHopLimit : ∀ o hops, calls.udpHopLimit o hops = ok { o with hop_limit := hops }
  dfMode : ∀ o mode, calls.dfMode o mode = ok { o with df_mode := mode }
  ipOptions : ∀ o options, calls.ipOptions o options = ok { o with ip_options := options }
  getUdpHopLimit : ∀ o, calls.getUdpHopLimit o = ok o.hop_limit
  getDfMode : ∀ o, calls.getDfMode o = ok o.df_mode
  getIpOptions : ∀ o, calls.getIpOptions o = ok o.ip_options
  newIpOptions : ∀ octets, ∃ answer, calls.newIpOptions octets = ok answer ∧ NewIpOptions octets.val answer
  ipOptionBytes : ∀ options, MadeByNew options →
    ∃ octets, calls.ipOptionBytes options = ok octets ∧ octets.val = ipOptionOctets options

/-- The calls that run. -/
def OptionsAreAsNamed : Prop := OptionsMeet nativeOptions

end NetAccept
