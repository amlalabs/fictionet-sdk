import IpLayer.Top.Admission.Named4
import IpLayer.Top.Error4.Refused
import IpLayer.Top.Form.InHost
import IpLayer.Top.Inside.Class4

/-! # A transport hands back an IPv4 datagram of the host itself

The Destination Unreachable about it is what the rules want inside the host. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}

/-- **A datagram to an address `d` of the host.** Inside the host its source is a hop away, so that no hop is no reason
to owe nothing. -/
theorem RoutedInv.refused_local4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) {now : U64} (clock : now = s.host.now)
    {p : Slice U8}
    (why : Refused) {d : U32} (to_ : d.val = v4Dst (wire p.val))
    (own : IsLocal4 e4 d ∨ (hostView c e4 e6 r4 r6 s.host).takes4 d = true ∧ bcast4 e4 d = false) :
    let cfg := insideHost (hostConfigTaking (hostOf c e4 e6 g4 g6) (takenInside4 e4 d))
    (∃ host owe left drops, Refused4 mem c e4 e6 r4 r6 g4 g6 s q cfg now .Unicast true p why host owe left drops) ∨
      ∃ host no left drops, RefusedLost4 mem c e4 e6 r4 r6 g4 g6 s q cfg now .Unicast true p why host no left drops := by
  intro cfg
  have valid := inv.cfgOk.at1280 (any := false)
  have single : SingleHost4 e4 d := own.elim (.of_local valid) fun ⟨takes, quiet⟩ => .of_unicast (by
    simp only [IpAdmissionView.takes4, Bool.and_eq_true] at takes; exact takes.1.2) quiet
  have same {h : fictionet_proto_ip.ipv4.Header} (read : TakenPost p h) : d = h.destination :=
    UScalar.eq_of_val_eq (to_.trans read.destination_eq.symm)
  refine inv.refused4 clock .Unicast true p why (fun h read => ?_) (fun h read _ => same read ▸ single)
    (broadcast4_hostOf_iff c e4 e6 g4 g6) fun key four => ?_
  · obtain rfl := same read
    rw [Bool.true_or]
    have mine : cfg.local4 (destination4 (wire p.val)) = true := by
      rw [show destination4 (wire p.val) = _ from
        slice4_word (by have := read.well_formed.1; omega) read.destination_eq]
      exact local4_takenInside4
    have there := addressed4_inside inv.reads valid inv.groups4Len inv.groups4Take read.well_formed.1 read.source_eq
      read.destination_eq own
    dsimp only [hostView] at there
    rw [hostOf_heldInside4] at there
    exact there.elim (fun ⟨addressed, class_⟩ => ⟨_, class_, iff_of_true rfl ⟨addressed, mine, nofun⟩⟩)
      fun ⟨foreign, class_⟩ => ⟨_, class_, iff_of_false nofun fun both => foreign both.1⟩
  · simp [HostPaths.sendLimit, discovers, four, cfg, insideHost, hostConfigTaking, hostOf, RfcFormIpReading.ipHostOf]

end IpLayerTop
