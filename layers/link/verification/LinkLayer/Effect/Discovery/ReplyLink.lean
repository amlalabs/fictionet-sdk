import Library
import FictionetLayerLink

/-! # `discovery::Link::reply_link`, the one place proofs read it

`reply_link` chooses the Ethernet destination address for a solicited Neighbor
Advertisement: the all-nodes multicast address when `destination == ALL_NODES`,
else the solicitation's Source Link-Layer Address option when present, else the
Neighbor Cache's resolved link address. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The effect relation of `discovery::Link::reply_link`. -/
inductive ReplyLinkRun (s : Link M A N O N6 R6 D6 Ow OU) (destination : U128)
    (slla : Option (Std.Array U8 6#usize)) : Option (Std.Array U8 6#usize) → Prop
  | allNodes {mac : Std.Array U8 6#usize}
      (isAll : destination = nd.ALL_NODES)
      (group : nd.group_link nd.ALL_NODES = ok mac) :
      ReplyLinkRun s destination slla (some mac)
  | fromSlla {mac : Std.Array U8 6#usize}
      (notAll : destination ≠ nd.ALL_NODES)
      (hasSlla : slla = some mac) :
      ReplyLinkRun s destination slla (some mac)
  | fromCache {res : Option (Std.Array U8 6#usize)}
      (notAll : destination ≠ nd.ALL_NODES)
      (noSlla : slla = none)
      (resolved : nd.Nd.resolved mem s.nd destination = ok res) :
      ReplyLinkRun s destination slla res

theorem reply_link_effect (s : Link M A N O N6 R6 D6 Ow OU) (destination : U128)
    (slla res : Option (Std.Array U8 6#usize)) :
    discovery.Link.reply_link mem s destination slla = ok res ↔
      ReplyLinkRun mem s destination slla res := by
  constructor
  · intro h
    unfold discovery.Link.reply_link at h
    by_cases hall : destination = nd.ALL_NODES
    · rw [ite_eq_left hall] at h
      obtain ⟨mac, hgrp, hok⟩ := Library.bind_ok_inv h
      simp only [ok.injEq] at hok
      subst hok
      exact .allNodes hall hgrp
    · rw [ite_eq_right hall] at h
      cases slla with
      | none =>
        exact .fromCache hall rfl h
      | some mac =>
        simp only [ok.injEq] at h
        subst h
        exact .fromSlla hall rfl
  · intro h
    unfold discovery.Link.reply_link
    cases h with
    | allNodes isAll group =>
      rw [ite_eq_left isAll, group, Std.bind_ok]
    | fromSlla notAll hasSlla =>
      rw [ite_eq_right notAll, hasSlla]
    | fromCache notAll noSlla resolved =>
      rw [ite_eq_right notAll, noSlla]
      exact resolved

end LinkEffect
