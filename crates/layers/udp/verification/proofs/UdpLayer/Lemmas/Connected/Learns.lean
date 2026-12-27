import UdpLayer.Effect.Connected.PathError

/-! # What `ConnectedUdp` learns of a path -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp.connected fictionet_interface_datagrams DatagramsEffect

set_option autoImplicit false

namespace UdpLayerRfc

variable {binding : ConnectedUdp} {error : Errored (Slice U8)} {quoted : Slice U8}

private theorem reported (about : UdpEffect.AboutSent binding error quoted) :
    (erroredTooBigOf error).map (fun report => (report.destination, report.mtu.val)) =
      (reportedMtu error).map (fun mtu => (binding.remote.address, mtu)) := by
  have between := about.addressed
  rw [endpoints_addresses_eq] at between
  cases control : error.control_endpoints <;> cases ends : error.quoted_endpoints <;>
    simp_all [erroredTooBigOf, reportedMtu, isTooBigMessage, erroredIsIpv6]

theorem learnt_of_path {limit : Option U32} (about : UdpEffect.AboutSent binding error quoted)
    (path : TransportLimitRun error limit) :
    Learnt binding { binding with
      outer_limit := limit.elim binding.outer_limit
        (core.cmp.impls.OrdU32.min binding.outer_limit)
      outer_lesson := erroredTooBigOf error } error where
  rest := rfl
  lesson := reported about
  limit := by
    have reported := reported about
    unfold limitAfter
    cases path with
    | limited reports usable value =>
      cases mtu : reportedMtu error with
      | none => simp [reports, mtu] at reported
      | some mtu =>
        simp only [reports, mtu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at reported
        rw [← reported.2]
        refine Eq.trans ?_ (ite_eq_right usable).symm
        simp only [Option.elim, core.cmp.impls.OrdU32.min]
        split <;> scalar_tac
    | unlimited unusable =>
      cases mtu : reportedMtu error with
      | none => rfl
      | some mtu =>
        cases reports : erroredTooBigOf error with
        | none => simp [reports, mtu] at reported
        | some report =>
          simp only [reports, mtu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at reported
          rw [← reported.2]
          exact (ite_eq_left (unusable report reports)).symm

end UdpLayerRfc
