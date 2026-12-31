import TcpLayer.Top.Calls.New

/-! # The release theorem's statement, written out

`tcp_meets_rfc` names only the RFC spec, the reading of it, the storage laws and functions of the
translation: that is what the RFC acceptance test reads. The proofs use shorter names for the same
things: `TcpInit` for what a caller gives a new host, `startTcp` for the three calls that make one,
`tcpForm` for the form. `written_out_iff` proves the two wordings from each other, for any layer
`takes` and API `api`: nothing is lost or gained by the short names. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type}

/-- The form with the key's cookie tag named by its reading. -/
theorem tcpForm_written (config : TcpHostConfig) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (deviceMtu : U32) :
    tcpForm config key cookieKey deviceMtu =
      formWithSettle fun l => formWithResolution Msg (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0
        tcpEndpointConfig (config.after l).runs (cookieKey.map TcpLayerCookieTag.keyTag) (SettledBefore l) := by
  rw [← tcpCookieTags_eq_map]
  rfl

theorem written_out_iff (mem : memory.Memory M Bf Rn Rw Ow)
    (takes : fictionet_core.layer.Takes (Tcp M Bf Rn Rw Ow) Bl Ab Rf Ur fictionet_core.layer.NoUnit
      Rd Nr Unit)
    (api : (RowPlaces → Option (memory.RowMemory Bf Rn)) → U32 → Api (Tcp M Bf Rn Rw Ow) TcpSettleCall TcpSettleAnswer) :
    (∃ Rel : TcpInit M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Prop,
      Starts (startTcp mem) Rel ∧
      ∀ memoryOf c, MeetsRfc takes (api memoryOf c.deviceMtu.val)
        (tcpForm (c.host mem) c.key c.cookieKey c.deviceMtu.val) tcpReadingWithSettle
        TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True) (Rel c)
        (arrivalEvidence := some (tcpArrivalEvidence c.deviceMtu.val))) ↔
    ∃ Rel : _ → Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Prop,
      Starts (S := Tcp M Bf Rn Rw Ow) (fun (c : memory.Config × memory.Arenas M Bf Rn Rw Ow ×
          Std.Array U8 32#usize × Option (Std.Array U8 32#usize) ×
          { m : U32 // m = 0#u32 ∨ (68 ≤ m.val ∧ m.val ≤ 65535) }) => do
        let (config, arenas, key, cookieKey, deviceMtu) := c
        let made ← Tcp.new mem config arenas key
        match made with
        | none => ok none
        | some made =>
          let keyed ← match cookieKey with
            | none => ok made
            | some k => Tcp.set_cookie_key mem made { seed := k }
          let placed ← Tcp.set_device_mtu mem keyed deviceMtu.val
          ok (some placed)) Rel ∧
      ∀ memoryOf config arenas key cookieKey deviceMtu, MeetsRfc takes (api memoryOf deviceMtu.val)
        (formWithSettle fun l =>
          let sizes := (tcpHostConfig mem config arenas.rows).after l
          formWithResolution fictionet_interface_datagrams.IcmpMessage
            (tcpNamedConfigOf sizes.receive_bytes deviceMtu.val) key 0 tcpEndpointConfig sizes.runs
            (cookieKey.map TcpLayerCookieTag.keyTag) (SettledBefore l))
        tcpReadingWithSettle TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True)
        (Rel (config, arenas, key, cookieKey, deviceMtu))
        (arrivalEvidence := some (tcpArrivalEvidence deviceMtu.val)) := by
  constructor
  · rintro ⟨Rel, starts, meets⟩
    refine ⟨fun c => Rel ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩, fun c => ?_,
      fun memoryOf config arenas key cookieKey deviceMtu => ?_⟩
    · exact starts ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩
    · have at_ := meets memoryOf ⟨config, arenas, key, cookieKey, deviceMtu⟩
      rwa [tcpForm_written] at at_
  · rintro ⟨Rel, starts, meets⟩
    refine ⟨fun c => Rel (c.config, c.arenas, c.key, c.cookieKey, c.deviceMtu), fun c => ?_,
      fun memoryOf c => ?_⟩
    · exact starts (c.config, c.arenas, c.key, c.cookieKey, c.deviceMtu)
    · rw [tcpForm_written]
      exact meets memoryOf c.config c.arenas c.key c.cookieKey c.deviceMtu

end TcpTop
