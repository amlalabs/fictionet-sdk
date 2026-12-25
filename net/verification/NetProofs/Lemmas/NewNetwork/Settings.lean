import NetProofs.Acceptance.NewNetwork
import TcpLayer.Top.Limits
import UdpLayer.Top.Limits

/-! # Each call on the settings changes its own and no other

The one place the bodies of `Config`'s and `Builder`'s setters, `Limits::new`,
`Limits::tcp` and `Limits::udp` are opened. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open SameVec (thenOk)

set_option autoImplicit false

namespace NetAccept

theorem settings_kept : SettingsKept native where
  config _ _ _ _ _ := by
    unfold native fictionet_net.net.config.Config.new
    rfl
  udpPorts _ _ := by
    unfold native fictionet_net.net.config.Config.impl.udp_ports
    rfl
  cookieKey _ _ := by
    unfold native fictionet_net.net.config.Config.impl.cookie_key
    rfl
  receiveLimit _ _ := by
    unfold native fictionet_net.net.config.Config.impl.receive_limit
    rfl
  builder config := by
    obtain ⟨runs, counted, _⟩ := TcpLayerTop.runs_for_val 0#usize
    refine ⟨{
        tcp := {
          connections := 0#usize, receive_bytes := 0#usize, send_bytes := 0#usize, runs
          early_runs := fictionet_layer_tcp.memory.EARLY_RUNS, resets := fictionet_layer_tcp.RESETS }
        udp := {
          sockets := 0#usize, entries := 1#usize, payload_bytes := fictionet_layer_udp.MIN_RECEIVE_BUFFER } },
      ?_, rfl, rfl, rfl, rfl, TcpLayerTop.resets_some, Nat.zero_le _, Nat.zero_le _, Nat.one_ne_zero,
      UdpLayerTop.min_receive_buffer_val.ge⟩
    simp only [native,
      fictionet_net.net.NetBorrowTcpBorrowUdp0FalseMutSliceTcpEntryMutSliceU8MutSliceRunMutSliceConnMutSliceU8MutSliceRunMutSliceOwedMutSliceUdpEntryMutSliceMetaMutSliceU8MutSliceSocketMutSliceMetaMutSliceU8AddressesArrayU324ArrayU128471726000.builder,
      fictionet_net.net.builder.BuilderFalse71726000.new, fictionet_net.net.limits.Limits.new, counted, bind_ok]
  tcp b connections receive send := by
    obtain ⟨runs, counted, meaning⟩ := TcpLayerTop.runs_for_val send
    refine ⟨runs, meaning, ?_⟩
    unfold native fictionet_net.net.builder.Builder.tcp fictionet_net.net.limits.Limits.impl.tcp
    exact thenOk (thenOk counted rfl) rfl
  udp _ _ _ _ := by
    unfold native fictionet_net.net.builder.Builder.udp fictionet_net.net.limits.Limits.impl.udp
    exact thenOk rfl rfl
  limits _ _ := by
    unfold native fictionet_net.net.builder.Builder.impl.limits
    rfl
  acquiring _ := by
    unfold native fictionet_net.net.builder.Builder.acquiring
    rfl
  ipArenas _ _ _ := by
    unfold native fictionet_net.net.builder.Builder.ip_arenas
    rfl

end NetAccept
