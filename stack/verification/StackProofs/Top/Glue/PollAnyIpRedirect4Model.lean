import StackProofs.Top.Glue.PollAnyIpRedirectEvent
import StackProofs.Top.Glue.PollAnyIpTakenAsHeld4
import StackProofs.Top.Glue.PollAnyIpNextHop4
import StackProofs.Top.Glue.PollNativeRoutedV4Redirect

/-! # The host that reads an IPv4 Redirect

It counts two addresses it may only take in: the one the Redirect came to, and the source of
the datagram the Redirect quotes, whose next hop is asked for. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}

/-- The address asked puts nothing off-link that was on-link from the quoted source. -/
theorem direct4_redirectHost {cfg : HostConfig} {asked quoted : TakenAddress} {source destination : List UInt8}
    (free : ∀ d, asked.v4 = some d → cfg.local4 (natBytes 4 d.val) = false)
    (onLink : direct4 (hostConfigTaking cfg quoted) source destination = true) :
    direct4 (redirectHost cfg asked quoted) source destination = true := by
  unfold direct4 connected4 at onLink ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true] at onLink ⊢
  refine onLink.imp id (Or.imp ?_ id)
  rintro ⟨own, net⟩
  have inner : (quoted.names4 source = true) ∨ quoted.names4 source = false ∧ cfg.local4 source = true := by
    have either : (cfg.local4 source || quoted.names4 source) = true := own
    cases names : quoted.names4 source with
    | true => exact .inl rfl
    | false => rw [names, Bool.or_false] at either; exact .inr ⟨rfl, either⟩
  refine ⟨?_, ?_⟩
  · show ((cfg.local4 source || asked.names4 source) || quoted.names4 source) = true
    rcases inner with names | ⟨_, held⟩
    · rw [names, Bool.or_true]
    · rw [held]; rfl
  · have mask : (redirectHost cfg asked quoted).mask4 source = (hostConfigTaking cfg quoted).mask4 source := by
      show (if quoted.names4 source then _ else (if asked.names4 source then _ else cfg.mask4 source)) =
        (if quoted.names4 source then _ else cfg.mask4 source)
      rcases inner with names | ⟨names, held⟩
      · rw [names]; rfl
      · rw [names]
        have other : asked.names4 source = false := by
          unfold TakenAddress.names4
          cases is : asked.v4 with
          | none => rfl
          | some d =>
            refine beq_eq_false_iff_ne.mpr fun same_ => ?_
            rw [same_, free d is] at held; cases held
        rw [other]; rfl
    unfold sameNet4 at net ⊢
    rw [mask]; exact net

/-- Off-link from the quoted source, the address asked does not change the first hop. -/
theorem firstHop_redirectHost {cfg : HostConfig} {asked quoted : TakenAddress} {paths : HostPaths}
    {source destination hop : List UInt8} {tos : Nat}
    (free : ∀ d, asked.v4 = some d → cfg.local4 (natBytes 4 d.val) = false)
    (far : direct4 (redirectHost cfg asked quoted) source destination = false) :
    FirstHop (redirectHost cfg asked quoted) paths ⟨false, source, destination, tos⟩ hop ↔
      FirstHop (hostConfigTaking cfg quoted) paths ⟨false, source, destination, tos⟩ hop := by
  refine firstHop4_congr ?_ rfl rfl
  rw [far]
  exact (Bool.eq_false_iff.mpr fun near => by rw [direct4_redirectHost free near] at far; cases far).symm

#print axioms direct4_redirectHost
#print axioms firstHop_redirectHost

end StackGlue.Poll
