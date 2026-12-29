import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Tx.Memory
import FictionetLayerIp.Groups.routes_ROUTES
import LinkLayer.Inv.State.Memory
import StackProofs.Effect.Stack.SyncLinkDue
import Library
import FictionetStack.Groups.IpArena_Insts_Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage16ArrayU8MBArrayPathMtu461ArrayPmtu661
import StackProofs.Effect.Tx.Lookups

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_core

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect.Tx

variable {R MB : Usize}

/-- IP's preparation. -/
abbrev ipPrepare (R MB : Usize) :=
  fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem R MB)

/-- IP's answer to a frame the link will never send. -/
abbrev ipUnsent (R MB : Usize) :=
  fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem R MB)

/-- The link's header for a frame IP asks for. -/
abbrev linkHeader :=
  fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header lm.mem

/-- The link's retry for a frame it cannot head yet. -/
abbrev linkWantRetry :=
  fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry lm.mem

/-- The stack asks the link for the next hop of IP's message, or puts the lookup off: then the message waits for what
the lower layers do next. -/
def askRetry (s : stackOn! lm R MB) (request : fictionet_interface_packets.Frame U32) :
    Result (stackOn! lm R MB × Option layer.Retry) := do
  let (off, s) ← tx.Stack.puts_off lm.mem s request
  if off then ok (s, some .OnLowerProgress)
  else do
    let (retry, link) ← linkWantRetry s.link s.last_now request
    ok ({s with link}, retry)

/-- The link was asked, or the lookup is put off and nothing else changed. -/
theorem askRetry_ran {s asked : stackOn! lm R MB} {request : fictionet_interface_packets.Frame U32} {retry : Option layer.Retry}
    (ran : askRetry s request = ok (asked, retry)) :
    (∃ link, linkWantRetry s.link s.last_now request = ok (retry, link) ∧ asked = {s with link}) ∨
      asked = {s with lookups := .PutOff} ∧ retry = some .OnLowerProgress := by
  unfold askRetry at ran
  obtain ⟨⟨off, left⟩, put, rest⟩ := Library.bind_ok_inv ran
  rcases puts_off_ran put with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨⟨_, link⟩, want, rest⟩ := Library.bind_ok_inv rest
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj rest
    exact .inl ⟨link, want, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj rest
    exact .inr ⟨rfl, rfl⟩

/-- Before the lookups have their turn, one that the link is asked for takes no known neighbour's place. -/
theorem askRetry_unknown {s asked : stackOn! lm R MB} {request : fictionet_interface_packets.Frame U32} {retry : Option layer.Retry}
    (ran : askRetry s request = ok (asked, retry)) (first : s.lookups ≠ .Now) :
    asked.link = s.link ∨ fictionet_layer_link.Link.takes_known lm.mem s.link request.next_hop = ok false := by
  unfold askRetry at ran
  obtain ⟨⟨off, _⟩, put, rest⟩ := Library.bind_ok_inv ran
  rcases puts_off_ran put with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr (puts_off_unknown put first)
  · exact .inl (congrArg (·.link) (Library.ok_pair_inj rest).1.symm)

/-- The link is asked, or need not be. -/
theorem askRetry_returns {s : stackOn! lm R MB} {request : fictionet_interface_packets.Frame U32}
    (known : ∃ known, fictionet_layer_link.Link.takes_known lm.mem s.link request.next_hop = ok known)
    (want : ∃ r, linkWantRetry s.link s.last_now request = ok r) :
    ∃ asked retry, askRetry s request = ok (asked, retry) := by
  obtain ⟨_, want⟩ := want
  obtain ⟨_, _, put⟩ := puts_off_returns known
  unfold askRetry
  rw [put, bind_ok]
  rcases puts_off_ran put with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, want, bind_ok]; exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- A turn that the lookups have stays theirs. -/
theorem askRetry_keeps_now {s asked : stackOn! lm R MB} {request : fictionet_interface_packets.Frame U32}
    {retry : Option layer.Retry} (ran : askRetry s request = ok (asked, retry)) (turn : s.lookups = .Now) :
    asked.lookups = .Now := by
  unfold askRetry at ran
  rw [puts_off_eq, ite_eq_left turn, bind_ok] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact turn

/-- The exact IP preparation, including Link retry and terminal refusal. -/
theorem prepare_ip_eq (s : stackOn! lm R MB) :
    tx.Stack.prepare_ip lm.mem s = (do
      let (offered, ip) ← ipPrepare R MB s.ip s.last_now
      match offered with
      | none => ok (none, {s with ip})
      | some unit =>
        let (sending, link) ← linkHeader s.link unit.requested
        let (left, result) ← match sending with
          | .Now header => do
            let total ← header.len + unit.len
            let frameLen ← if total < header.least then ok header.least else ok total
            ok ({s with link, ip}, tx.IpStep.Emit
              { link_len := header.len, total, frame_len := frameLen, request := unit.requested })
          | .Later => do
            let (left, retry) ← askRetry {s with link, ip} unit.requested
            ok (left, tx.IpStep.DrainLink retry)
          | .Never why => do
            let ip ← ipUnsent R MB ip s.last_now why
            ok ({s with link, ip}, tx.IpStep.DrainLink none)
        let next ← Stack.sync_link_due lm.mem left
        ok (some result, next)) := by
  unfold tx.Stack.prepare_ip askRetry
  refine congrArg (Std.bind _) (funext fun ⟨offered, ip⟩ => ?_)
  cases offered with
  | none => rfl
  | some unit =>
    refine congrArg (Std.bind _) (funext fun ⟨sending, link⟩ => ?_)
    cases sending <;> try rfl
    simp only [puts_off_eq, Std.bind_assoc, uncurry_apply_pair]
    split
    · simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
    · simp only [Std.bind_assoc]
      refine congrArg (Std.bind _) (funext fun known => ?_)
      cases known <;> simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]

/-- What the link has after it gave the header and after it was asked for the next hop, it has after IP's preparation.
The stack's clock stays. -/
theorem prepare_ip_link {P : _ → Prop} {s next : stackOn! lm R MB} {step : Option tx.IpStep}
    (ran : tx.Stack.prepare_ip lm.mem s = ok (step, next)) (before : P s.link)
    (headed : ∀ {request sending link}, linkHeader s.link request = ok (sending, link) → P link)
    (asked : ∀ {link request retry after}, P link →
      linkWantRetry link s.last_now request = ok (retry, after) → P after) :
    P next.link ∧ next.last_now = s.last_now := by
  rw [prepare_ip_eq] at ran
  obtain ⟨⟨offered, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  cases offered with
  | none => cases (Library.ok_pair_inj ran).2; exact ⟨before, rfl⟩
  | some _ =>
    obtain ⟨⟨sending, link⟩, header, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨left, _⟩, decided, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, synced, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    cases Library.ok_inj ((sync_link_due_run left).symm.trans synced)
    have first : P link := headed header
    change P left.link ∧ left.last_now = s.last_now
    cases sending with
    | Now _ =>
      obtain ⟨_, _, decided⟩ := Library.bind_ok_inv decided
      obtain ⟨_, _, decided⟩ := Library.bind_ok_inv decided
      cases (Library.ok_pair_inj decided).1
      exact ⟨first, rfl⟩
    | Later =>
      obtain ⟨⟨_, _⟩, wait, decided⟩ := Library.bind_ok_inv decided
      cases (Library.ok_pair_inj decided).1
      rcases askRetry_ran wait with ⟨_, want, rfl⟩ | ⟨rfl, _⟩
      · exact ⟨asked first want, rfl⟩
      · exact ⟨first, rfl⟩
    | Never _ =>
      obtain ⟨_, _, decided⟩ := Library.bind_ok_inv decided
      cases (Library.ok_pair_inj decided).1
      exact ⟨first, rfl⟩

/-- What IP has after it prepared, and after it was told that its frame goes nowhere, it has after the stack's
preparation of IP. -/
theorem prepare_ip_ip {P : _ → Prop} {s next : stackOn! lm R MB} {step : Option tx.IpStep}
    (ran : tx.Stack.prepare_ip lm.mem s = ok (step, next))
    (prepared : ∀ {offered ip}, ipPrepare R MB s.ip s.last_now = ok (offered, ip) → P ip)
    (unsent : ∀ {ip why after}, P ip → ipUnsent R MB ip s.last_now why = ok after → P after) : P next.ip := by
  rw [prepare_ip_eq] at ran
  obtain ⟨⟨offered, _⟩, offers, ran⟩ := Library.bind_ok_inv ran
  have first := prepared offers
  cases offered with
  | none => cases (Library.ok_pair_inj ran).2; exact first
  | some _ =>
    obtain ⟨⟨sending, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨left, _⟩, decided, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, synced, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    cases Library.ok_inj ((sync_link_due_run left).symm.trans synced)
    change P left.ip
    cases sending with
    | Now _ =>
      obtain ⟨_, _, decided⟩ := Library.bind_ok_inv decided
      obtain ⟨_, _, decided⟩ := Library.bind_ok_inv decided
      cases (Library.ok_pair_inj decided).1
      exact first
    | Later =>
      obtain ⟨⟨_, _⟩, wait, decided⟩ := Library.bind_ok_inv decided
      cases (Library.ok_pair_inj decided).1
      rcases askRetry_ran wait with ⟨_, _, rfl⟩ | ⟨rfl, _⟩ <;> exact first
    | Never _ =>
      obtain ⟨_, told, decided⟩ := Library.bind_ok_inv decided
      cases (Library.ok_pair_inj decided).1
      exact unsent first told

/-- IP waits only for a frame that the link cannot head yet. -/
theorem prepare_ip_waits {s next : stackOn! lm R MB} {retry : layer.Retry}
    (ran : tx.Stack.prepare_ip lm.mem s = ok (some (.DrainLink (some retry)), next)) :
    ∃ request link, linkHeader s.link request = ok (.Later, link) := by
  rw [prepare_ip_eq] at ran
  obtain ⟨⟨offered, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  cases offered with
  | none => cases (Library.ok_pair_inj ran).1
  | some _ =>
    obtain ⟨⟨sending, _⟩, header, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, decided, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    have went := Option.some.inj (Library.ok_pair_inj ran).1
    cases sending with
    | Later => exact ⟨_, _, header⟩
    | Now _ =>
      obtain ⟨_, _, decided⟩ := Library.bind_ok_inv decided
      obtain ⟨_, _, decided⟩ := Library.bind_ok_inv decided
      cases Library.ok_inj decided
      cases went
    | Never _ =>
      obtain ⟨_, _, decided⟩ := Library.bind_ok_inv decided
      cases Library.ok_inj decided
      cases went

/-- An empty IP preparation updates IP alone and leaves the Link deadline cached. -/
theorem prepare_ip_empty (s : stackOn! lm R MB) (ip : _)
    (prepared : ipPrepare R MB s.ip s.last_now = ok (none, ip)) :
    tx.Stack.prepare_ip lm.mem s = ok (none, {s with ip}) := by
  rw [prepare_ip_eq, prepared, Std.bind_ok]
  rfl

/-- A pending link resolution preserves the exact retry and what asking left. -/
theorem prepare_ip_later (s : stackOn! lm R MB) (ip : _)
    (unit : layer.Header (fictionet_interface_packets.Frame U32)) (asked : stackOn! lm R MB)
    (retry : Option layer.Retry)
    (prepared : ipPrepare R MB s.ip s.last_now = ok (some unit, ip))
    (resolved : linkHeader s.link unit.requested = ok (.Later, s.link))
    (wait : askRetry {s with ip} unit.requested = ok (asked, retry)) :
    tx.Stack.prepare_ip lm.mem s = (do
      let next ← Stack.sync_link_due lm.mem asked
      ok (some (.DrainLink retry), next)) := by
  rw [prepare_ip_eq]
  simp only [prepared, resolved, wait, Std.bind_ok, uncurry_apply_pair]

/-- A terminal link refusal returns the unsent IP writeback and a drain decision. -/
theorem prepare_ip_never (s : stackOn! lm R MB) (offeredIp nextIp : _)
    (unit : layer.Header (fictionet_interface_packets.Frame U32))
    (why : fictionet_interface_datagrams.SendRefusal)
    (prepared : ipPrepare R MB s.ip s.last_now = ok (some unit, offeredIp))
    (resolved : linkHeader s.link unit.requested = ok (.Never why, s.link))
    (returned : ipUnsent R MB offeredIp s.last_now why = ok nextIp) :
    tx.Stack.prepare_ip lm.mem s = (do
      let next ← Stack.sync_link_due lm.mem { s with ip := nextIp }
      ok (some (.DrainLink none), next)) := by
  rw [prepare_ip_eq]
  simp only [prepared, resolved, returned, Std.bind_ok, uncurry_apply_pair]

end StackEffect.Tx

namespace StackDifftest

variable {R MB : Usize}

/-- Re-entering native IP preparation uses its newly produced next hop and
the current Link header decision. Successful resolution yields the actual
Emit plan and exact returned IP state, including any legitimate settling. -/
theorem prepare_ip_ready_from_current_header (s : stackOn! lm R MB)
    (ip : fictionet_layer_ip.Ip (IpArena R MB) (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) (Std.Array U8 R)
      (Std.Array fictionet_layer_ip.icmp.Message 16#usize) (Std.Array U8 MB) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
    (ipHeader : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))
    (linkHeader : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (prepared : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage16ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
      s.ip s.last_now = ok (some ipHeader, ip))
    (link : _)
    (resolved : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      lm.mem s.link ipHeader.requested = ok (.Now linkHeader, link))
    (sumFits : linkHeader.len.val + ipHeader.len.val ≤ Usize.max) :
    ∃ plan next, tx.Stack.prepare_ip lm.mem s = ok (some (.Emit plan), next) ∧
      plan.request = ipHeader.requested ∧ plan.link_len = linkHeader.len ∧
      plan.total.val = linkHeader.len.val + ipHeader.len.val ∧
      plan.frame_len.val = max plan.total.val linkHeader.least.val ∧
      next.ip = ip ∧ next.link = link ∧ next.last_now = s.last_now := by
  obtain ⟨total, added, totalVal⟩ := Library.ok_of_spec
    (Usize.add_spec (x := linkHeader.len) (y := ipHeader.len) (by scalar_tac))
  let frameLen := if total < linkHeader.least then linkHeader.least else total
  let plan : tx.IpOnlyPlan :=
    { link_len := linkHeader.len, total, frame_len := frameLen, request := ipHeader.requested }
  let next : stackOn! lm R MB :=
    { s with ip, link, link_due := if link.due < link.arp_due then link.due else link.arp_due }
  have length : frameLen.val = max total.val linkHeader.least.val := by
    by_cases pad : total < linkHeader.least
    · rw [show frameLen = linkHeader.least from ite_eq_left pad, Nat.max_eq_right (by scalar_tac)]
    · rw [show frameLen = total from ite_eq_right pad, Nat.max_eq_left (by scalar_tac)]
  refine ⟨plan, next, ?_, rfl, rfl, totalVal, length, rfl, rfl, rfl⟩
  rw [StackEffect.Tx.prepare_ip_eq]
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    (StackEffect.Tx.ipMem R MB) s.ip s.last_now = _ at prepared
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    lm.mem s.link ipHeader.requested = _ at resolved
  simp only [prepared, resolved, added, Std.bind_ok, uncurry_apply_pair]
  by_cases pad : total < linkHeader.least <;>
    by_cases due : link.due.val < link.arp_due.val <;>
    simp [pad, due, plan, frameLen, next, StackEffect.sync_link_due_eq,
      show (link.due < link.arp_due) ↔ link.due.val < link.arp_due.val from Iff.rfl]

end StackDifftest
