import IpLayer.Lemmas.SpecFields.HostState

/-! # A host that has done nothing yet, as the rules see it -/

open FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerBuild

/-- Concrete initial `Whole.State` with empty paths, queues, histories, and reassembly, and the
slot count and reply ring of the host. -/
def initialWholeState (slots ring : Nat) (pmtu4 pmtu6 : Nat := 61) (arenaData4 : Option Nat := none)
    (six : Whole.Six := ⟨[], [], none, none⟩) : Whole.State where
  paths := { routes := [], failed := [], positive := [], paths := [] }
  owed := []
  errors6 := []
  sent4 := []
  sent6 := []
  sent6Frag := []
  reasm := []
  slots := slots
  ring := ring
  pmtu4 := Whole.Pmtu4Cache.empty pmtu4
  pmtu6Slots := pmtu6
  reassembly_data4 := arenaData4
  six := six

theorem initialWholeState_initial {slots ring : Nat} {pmtu4 pmtu6 : Nat} {arenaData4 : Option Nat}
    {six : Whole.Six} (hs : 1 ≤ slots) (hr : 1 ≤ ring) :
    (initialWholeState slots ring pmtu4 pmtu6 arenaData4 six).Initial :=
  Whole.State.InitialFields.spec
    { paths_initial := ⟨rfl, rfl, rfl, rfl⟩, owed_nil := rfl, errors6_nil := rfl, sent4_nil := rfl,
      sent6_nil := rfl, sent6_frag_nil := rfl, reasm_nil := rfl, held_none := rfl, slots_pos := hs,
      ring_pos := hr, not_acquiring := rfl, any_ip_off := rfl, pmtu4_empty := rfl, link_mtu6_none := rfl }

end IpLayerBuild
