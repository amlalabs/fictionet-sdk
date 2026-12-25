import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Helpers
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynStampsMtu
import TcpLayer.Inv.TopInv.FirstValues

/-! # A listener takes the SYN's first MSS and its first Window Scale, and timestamps only from it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopHandshakeArriveListenSyn

/-- The values of the row a listener's SYN leaves (`Conn::accept_syn`). -/
theorem listenSyn_firstOf {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lawful : PoolProofs.Lawful bR bM) {c c' : conn.Conn B E}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sack : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {now : U64} {mtu : U32} {net : Network} {syn : Segment}
    (listen : c.state = .Listen)
    (run : user.Conn.accept_syn_with_mtu bR bM eR eM c decoded.options.mss decoded.options.window_scale
      sack sg ends now mtu = ok c')
    (mssHead : decoded.options.mss.map (·.val) = syn.mssValues.head?)
    (wsHead : decoded.options.window_scale.map (·.val) = syn.wsValues.head?)
    (stamps : sg.stamps = decoded.options.timestamps.map fun t => (t.value, t.echo))
    (tsChoice : OptionChoice syn.tsValues
      (decoded.options.timestamps.map fun ts => (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val))) :
    FirstOf (listenSynAgreed c' net decoded) syn := by
  refine .of_heads mssHead wsHead (fun m found => ?_) (fun s found => ?_) (fun on none_ => ?_)
  · obtain ⟨value, some_, rfl⟩ := Option.map_eq_some_iff.mp found
    unfold listenSynAgreed
    rw [some_]
    rfl
  · obtain ⟨value, some_, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, scaling, -⟩ :=
      TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_listen_spec bR bM eR eM lawful c c' _ _ _ _ _ _ _
        listen run
    obtain ⟨shift, same, value_⟩ :=
      TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_shift_on bR bM eR eM lawful c c' _ _ _ _ _ _ _
        listen run (scaling.mpr (by rw [some_]; rfl))
    cases some_.symm.trans same
    exact value_
  · have offered := TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_stamps bR bM eR eM lawful c c' _ _ _ _ _ _ _
      listen run
    have has := ((Bool.and_eq_true _ _).mp (offered.symm.trans on)).2
    rw [none_] at tsChoice
    rw [stamps, Option.isSome_map] at has
    obtain ⟨ts, some_⟩ := Option.isSome_iff_exists.mp has
    rw [some_] at tsChoice
    simp [OptionChoice] at tsChoice

end TcpLayerTopHandshakeArriveListenSyn
