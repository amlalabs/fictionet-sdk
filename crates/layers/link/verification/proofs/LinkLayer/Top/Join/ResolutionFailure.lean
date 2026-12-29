import LinkLayer.Effect.Discovery.Resolving
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Top.Deps.MeetsRfc

/-! # The address a Link resolution-failure notice names -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore

open LinkReceiveLimit (Unlimited)

set_option autoImplicit false

namespace LinkEffect

variable {lm : _root_.Link.Calls.LinkMemory}

/-- If a resolution reported for the request is failed in the same
cache, the queued notice names precisely the reported address. -/
theorem resolving_failure_names_reported {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (room : s.owed_up_len.val < s.owed_up.val.length) (now : U64)
    {request : fictionet_interface_packets.Frame U32} {token : U128}
    (resolving : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 lm.mem s request =
      ok (some token, s)) :
    ∃ address beforePass,
      request.next_hop = .V6 address ∧
      discovery.Link.fail_resolution6 lm.mem s now (core.num.U128.from_be_bytes address) =
        discovery.Link.pass_router lm.mem beforePass (core.num.U128.from_be_bytes address) ∧
      ringElems beforePass.owed_up.val beforePass.owed_up_start.val beforePass.owed_up_len.val beforePass.owed_up.val.length =
        ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val s.owed_up.val.length ++
          [.Unreachable token] := by
  obtain ⟨answer, run, read⟩ := resolving_v6_read s request
  have reported := (Prod.mk.inj (Result.ok_injective (run.symm.trans resolving))).1
  obtain ⟨address, index, row, hop, selected, within, slot, addressEq, _, _, tokenEq, _⟩ :=
    read token reported
  obtain ⟨place, lookup⟩ := place_spec s.nd (core.num.U128.from_be_bytes address)
  have placeEq := Result.ok_injective (lookup.run.symm.trans selected)
  subst place
  obtain ⟨nonzero, _⟩ := lookup.found within
  obtain ⟨beforePass, _, failure⟩ :=
    fail_resolution6_room s now (core.num.U128.from_be_bytes address) inv.owed_up_start_lt room
      inv.owed_start_lt inv.owed_len_le index within row slot addressEq nonzero (lookup.no_dup nonzero)
  exact ⟨address, beforePass, hop, failure.run, by simpa only [tokenEq] using failure.up_ring⟩

end LinkEffect

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

open Machines.Calls

private theorem kept_resolving {c : _root_.Link.Calls.Config} {l : List _root_.Link.Calls.Ev}
    {h : _} (kept : Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading l h)
    (token : U128) :
    Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading l (h ++ [.resolving token.val]) := by
  refine ⟨kept.allowed, ?_, ?_, ?_, ?_⟩
  · simpa [tookBelow_append, tookBelow] using kept.below
  · simpa [tookAbove_append, tookAbove] using kept.above
  · simpa using kept.up
  · simpa using kept.down

/-- The link's resolution read keeps the RFC relation and records the
answer from its live, incomplete neighbour entry. -/
theorem TopRel.resolving_v6 {c : _root_.Link.Calls.Config} {s : lm.State}
    {l : List _root_.Link.Calls.Ev} {h : _} (rel : TopRel c s l h)
    (request : fictionet_interface_packets.Frame U32) :
    ∃ token,
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 lm.mem s request =
        ok (token, s) ∧
      TopRel c s l (h ++ token.toList.map fun t => Ev.resolving t.val) := by
  obtain ⟨token, run, _⟩ := LinkEffect.resolving_v6_read s request
  refine ⟨token, run, ?_⟩
  cases token with
  | none => simpa using rel
  | some t =>
    obtain ⟨q, related⟩ := rel
    refine ⟨q, { related with kept := ?_ }⟩
    have prior := related.kept
    refine ⟨prior.allowed, ?_, ?_, ?_, ?_⟩
    · simpa [tookBelow_append, tookBelow] using prior.below
    · simpa [tookAbove_append, tookAbove] using prior.above
    · simpa using prior.up
    · simpa using prior.down

/-- The resolution read preserves whichever relation the link constructor
established, including bare IP and Ethernet below the IPv6 minimum MTU. -/
theorem link_rel_resolving {Rel : _}
    (shape : (∃ c, Rel = Unlimited (TopRel c)) ∨ (∃ c, Rel = Unlimited (LinkLayerDisabledV6Eth.DisabledV6EthRel c)) ∨
      (∃ c, Rel = Unlimited (LinkLayerBareIp.BareIpRel c)))
    {s : lm.State} {l : List _root_.Link.Calls.Ev} {h : _}
    (rel : Rel s l h) (request : fictionet_interface_packets.Frame U32) :
    ∃ token,
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 lm.mem s request =
        ok (token, s) ∧
      Rel s l (h ++ token.toList.map fun t => Ev.resolving t.val) := by
  rcases shape with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
  · obtain ⟨token, run, after⟩ := rel.1.resolving_v6 request
    exact ⟨token, run, after, rel.2⟩
  · obtain ⟨token, run, _⟩ := LinkEffect.resolving_v6_read s request
    refine ⟨token, run, ?_⟩
    cases token with
    | none => simpa using rel
    | some t =>
      obtain ⟨⟨q, runs, kept, inv⟩, unlimited⟩ := rel
      exact ⟨⟨q, runs, kept_resolving kept t, inv⟩, unlimited⟩
  · obtain ⟨token, run, _⟩ := LinkEffect.resolving_v6_read s request
    refine ⟨token, run, ?_⟩
    cases token with
    | none => simpa using rel
    | some t =>
      obtain ⟨⟨q, runs, kept, inv⟩, unlimited⟩ := rel
      exact ⟨⟨q, runs, kept_resolving kept t, inv⟩, unlimited⟩

#print axioms link_rel_resolving
#print axioms TopRel.resolving_v6

end LinkLayerTop
