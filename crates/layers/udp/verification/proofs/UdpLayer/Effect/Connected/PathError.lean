import DatagramsInterface.Effect.EndpointsAddresses
import DatagramsInterface.Effect.TransportLimit
import FictionetLayerUdp.Groups.connected_ConnectedUdp_path_error
import PzProofs
import UdpLayer.Effect.Connected.AddressNe
import UdpLayer.Effect.Connected.InnerCapacity
import UdpLayer.Effect.Connected.Untold
import UdpLayer.Lemmas.Rfc.IpRecord
import UdpLayer.Top.Connected.Carried

/-! # `ConnectedUdp::path_error`, the one place proofs read it

It reads an ICMP error about a datagram the binding sent as one about the
datagram that was carried, and lowers the binding's bound to the path's. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp fictionet_layer_udp.connected
open fictionet_interface_datagrams DatagramsEffect UdpLayerRfc

set_option autoImplicit false

namespace UdpEffect

/-- `error`, which quotes the octets `quoted`, is about a datagram from the
binding's local UDP endpoint to its remote one, and is one UDP tells of. -/
structure AboutSent (binding : ConnectedUdp) (error : Errored (Slice U8)) (quoted : Slice U8) :
    Prop where
  addressed : DatagramEndpoints.addresses error.quoted_endpoints =
    ok (binding.local.address, binding.remote.address)
  one_family : erroredIsIpv6 error = (binding.local.address matches .V6 _)
  told : untold error = ok false
  ports : ∃ b0 b1 b2 b3 rest, quoted.val = b0 :: b1 :: b2 :: b3 :: rest ∧
    binding.local.port = core.num.U16.from_be_bytes (Array.make 2#usize [b0, b1]) ∧
    binding.remote.port = core.num.U16.from_be_bytes (Array.make 2#usize [b2, b3])

/-- What `path_error` answers, and the binding it leaves. -/
inductive PathErrorRun (binding : ConnectedUdp) (error : Errored (Slice U8)) (quoted : Slice U8) :
    Option (Errored (Slice U8)) × ConnectedUdp → Prop
  | passed {up : Errored (Slice U8)} {limit : Option U32} (about : AboutSent binding error quoted)
      (path : TransportLimitRun error limit) (carried : CarriedError binding error up) :
      PathErrorRun binding error quoted (some up,
        { binding with
          outer_limit := limit.elim binding.outer_limit
            (core.cmp.impls.OrdU32.min binding.outer_limit)
          outer_lesson := erroredTooBigOf error })
  | dropped (other : ¬ AboutSent binding error quoted) :
      PathErrorRun binding error quoted (none, binding)

theorem path_error_effect {binding : ConnectedUdp} {error : Errored (Slice U8)}
    {quoted : Slice U8} {endpoints : DatagramEndpoints} {quiet : Bool}
    (octets : ErroredSharedASliceU8.quoted error = ok quoted)
    (paired : connected.endpoints binding.inner_source binding.inner_destination =
      ok (some endpoints))
    (between : DatagramEndpoints.addresses endpoints =
      ok (binding.inner_source, binding.inner_destination))
    (judged : untold error = ok quiet) :
    ∃ answer, ConnectedUdp.path_error binding error = ok answer ∧
      PathErrorRun binding error quoted answer := by
  generalize ran : ConnectedUdp.path_error binding error = result
  unfold ConnectedUdp.path_error at ran
  obtain ⟨⟨source, destination⟩, addressed⟩ :
      ∃ pair, DatagramEndpoints.addresses error.quoted_endpoints = ok pair :=
    ⟨_, endpoints_addresses_eq _⟩
  obtain ⟨otherSource, comparesSource, sameSource⟩ := address_ne source binding.local.address
  obtain ⟨otherDestination, comparesDestination, sameDestination⟩ :=
    address_ne destination binding.remote.address
  simp only [addressed, uncurry_apply_pair, comparesSource, comparesDestination, errored_ipv6_eq,
    octets, judged, bind_ok] at ran
  cases otherSource with
  | true => exact ⟨_, ran.symm, .dropped fun about => by grind [about.addressed]⟩
  | false =>
  cases otherDestination with
  | true => exact ⟨_, ran.symm, .dropped fun about => by grind [about.addressed]⟩
  | false =>
  cases sameSource.mp rfl
  cases sameDestination.mp rfl
  simp only [Bool.false_eq_true, ↓reduceIte] at ran
  have ports (b0 b1 b2 b3 : U8) (rest : List U8) (list : quoted.val = b0 :: b1 :: b2 :: b3 :: rest)
      (about : AboutSent binding error quoted) :
      binding.local.port = core.num.U16.from_be_bytes (Array.make 2#usize [b0, b1]) ∧
        binding.remote.port = core.num.U16.from_be_bytes (Array.make 2#usize [b2, b3]) := by
    obtain ⟨_, _, _, _, _, also, ports⟩ := about.ports
    simp only [list, List.cons.injEq] at also
    simpa only [← also] using ports
  obtain ⟨limit, limits, path⟩ := transport_limit_effect error
  obtain ⟨eight, header, eight_val⟩ := header_octets
  have carried : CarriedError binding error { error with
      quoted_endpoints := endpoints
      quoted_header_len :=
        core.num.U16.saturating_add error.quoted_header_len (UScalar.cast .U16 HEADER)
      upper := core.cmp.impls.OrdU32.min error.end (core.num.U32.saturating_add error.upper eight)
      protocol := binding.protocol } :=
    { whole := rfl, between
      header := by
        have value : (UScalar.cast .U16 HEADER).val = 8 := by
          simp [UScalar.cast_val_eq, UdpLayerSend.header_val]
        rw [core.num.U16.saturating_add_val_eq, value]
        scalar_tac
      upper := by
        have most := core.num.U32.saturating_add_val_eq error.upper eight
        simp only [core.cmp.impls.OrdU32.min]
        split <;> scalar_tac }
  split at ran <;> rename_i family <;> rw [bind_ok] at ran
  all_goals
    split at ran
    · exact ⟨_, ran.symm, .dropped fun about => by simp_all [about.one_family]⟩
    split at ran
    · exact ⟨_, ran.symm, .dropped fun about => by
        obtain ⟨_, _, _, _, _, list, -⟩ := about.ports
        have := congrArg List.length list
        simp at this
        scalar_tac⟩
    cases quiet with
    | true => exact ⟨_, ran.symm, .dropped fun about => by simp_all [about.told]⟩
    | false =>
    obtain ⟨b0, b1, b2, b3, rest, list⟩ := four_octets (quoted := quoted) (by scalar_tac)
    have read0 : Slice.index_usize quoted 0#usize = ok b0 := by
      rw [index_ok quoted 0#usize (by simp [Slice.length, list])]; simp [list]
    have read1 : Slice.index_usize quoted 1#usize = ok b1 := by
      rw [index_ok quoted 1#usize (by simp [Slice.length, list])]; simp [list]
    have read2 : Slice.index_usize quoted 2#usize = ok b2 := by
      rw [index_ok quoted 2#usize (by simp [Slice.length, list])]; simp [list]
    have read3 : Slice.index_usize quoted 3#usize = ok b3 := by
      rw [index_ok quoted 3#usize (by simp [Slice.length, list])]; simp [list]
    simp only [read0, read1, read2, read3, limits, paired, errored_too_big_eq, header, lift,
      Bool.false_eq_true, ↓reduceIte, bind_ok] at ran
    split at ran
    · exact ⟨_, ran.symm, .dropped fun about => by
        simp_all [(ports b0 b1 b2 b3 rest list about).1]⟩
    split at ran
    · exact ⟨_, ran.symm, .dropped fun about => by
        simp_all [(ports b0 b1 b2 b3 rest list about).2]⟩
    rename_i from_port to_port
    have about : AboutSent binding error quoted :=
      { addressed, told := judged
        one_family := by simp_all
        ports := ⟨b0, b1, b2, b3, rest, list,
          (bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr from_port)).symm,
          (bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr to_port)).symm⟩ }
    cases limit <;> rw [bind_ok] at ran <;> exact ⟨_, ran.symm, .passed about path carried⟩

end UdpEffect
