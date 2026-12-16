import StackProofs.Top.Glue.PollUdpColdWildcardManyState
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietSelect

/-! # What `Udp.pull` leaves with any number of queued cold wildcards and no SEND error owed

`ColdWildcardManyPullOutcome` lists the native results:
- `noSender`: no row is chosen;
- `readyHead`: the chosen head stays for `prepare`;
- `waiting`: the chosen head is a tracked wildcard with no source yet, and its
  row is deferred;
- `ordinaryRefused`: the chosen head is an ordinary packet that can never go; it
  is dropped and reported, and the run records the refusal;
- `wildcardRefused`: the chosen head is a tracked wildcard that does not fit; it
  is dropped and reported, and the ordinary run and history stay.

A drop takes the first native entry of one row (`ColdWildcardHeadDropped`). The
wildcards behind it on that row move up one place and have their source checked
again; every other wildcard stays. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- The wildcard with a source chosen by an earlier `prepare` forgotten: a pull
may choose another row. Any other wildcard is unchanged. -/
def ColdWildcardTracked.settled (t : ColdWildcardTracked) : ColdWildcardTracked :=
  { t with phase := match t.phase with | .prepared _ => .syncedHeld | phase => phase }

/-- The wildcard after the head of row `i` is dropped and the row's sources are
checked at `c`. -/
def ColdWildcardTracked.afterHead (c : Cfg) (i : Usize) (t : ColdWildcardTracked) : ColdWildcardTracked :=
  if t.occ.slot = i then ⟨t.occ, t.pos - 1, t.occ.recheckedPhase c⟩ else t

section ColdWildcardManyPullOutcome

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsMq (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `u'` is `u` without the first entry of row `i`, which satisfies `head`. The
later entries keep their order, octets and fields, with their source checked
again at `c`. Other rows keep all but their deferral mark. -/
structure ColdWildcardHeadDropped (mem : memory.Memory UM U P Rows Addr) (c : Cfg) (u u' : UdpState)
    (n i : Usize) (head : List U8 → Meta → Prop) : Prop where
  frame : UdpPullFrame u u'
  inside : i.val < n.val
  other : ∀ j, j.val < n.val → j ≠ i → UdpRowKept mem u.rows u'.rows j
  row : ∃ sock sock' m rest rest' met met', ∃ pay : Slice U8,
    (uRowsMq mem).row u.rows i = ok (some sock) ∧
    (uRowsMq mem).row u'.rows i = ok (some sock') ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: rest) met pay ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock'.tx rest' met' pay ∧
    head pay.val m ∧
    List.Forall₂ (StrictRechecked c.s4 c.s6 c.addrs) rest rest' ∧
    rest'.map (octetsOf pay.val) = rest.map (octetsOf pay.val) ∧
    SameSocket sock' sock ∧ sock'.rx = sock.rx ∧ sock'.wait_v6 = .None

/-- The result `(p, u')` of `Udp.pull` at `now` on `u`, whose queues hold the
wildcards `tracked`. `s1` is the state the native sender selection leaves. -/
inductive ColdWildcardManyPullOutcome (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (u u' : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem) (q : RunWithConfig)
    (tagged : List (Usize × Udp.Host.PendingSend)) (tracked : List ColdWildcardTracked)
    (wcLog : List ColdWildcardEvent) (now : U64) (p : layer.Pulled Ab) : Prop where
  | noSender (answer : p = .Nothing) (select : UdpSelectRun mem n u now u' none)
      (state : ColdWildcardManyTableState mem c₀ facts₀ n u' l h q tagged tracked none wcLog)
  | readyHead (i : Usize) (m : Meta) (answer : p = .Nothing)
      (select : UdpSelectRun mem n u now u' (some i)) (first : Udp.first mem u' i = ok (some m))
      (sendable : udpHeadSendable mem u' m = ok true)
      (state : ColdWildcardManyTableState mem c₀ facts₀ n u' l h q tagged tracked none wcLog)
  | waiting (t : ColdWildcardTracked) (s1 : UdpState) (answer : p = .Nothing)
      (select : UdpSelectRun mem n u now s1 (some t.occ.slot))
      (queued : t ∈ tracked) (head : t.pos = 0) (unchecked : t.phase = .unchecked)
      (noSource : coldWildcardNoSource t.occ.family u.source4 u.source6)
      (frame : UdpPullFrame u u') (chosen : u'.chosen = core.num.Usize.MAX)
      (deferral : now < core.num.U64.MAX → u'.deferred_at = now ∧
        ∃ sock, (uRowsMq mem).row u'.rows t.occ.slot = ok (some sock) ∧ sock.deferred = true)
      (rows : ∀ i, i.val < n.val → UdpRowKept mem u.rows u'.rows i)
      (state : ColdWildcardManyTableState mem c₀ facts₀ n u' l h q tagged tracked none wcLog)
  /-- `packet`, the first native entry of row `i`, is dropped and reported. -/
  | ordinaryRefused (i : Usize) (s1 : UdpState) (earlier later : List (Usize × Udp.Host.PendingSend))
      (packet : Udp.Host.PendingSend) (why : Udp.Host.SendRefusal) (q' : RunWithConfig)
      (answer : (p = .Up (.Sent (.Refused .DoesNotFit)) ∧ why = .doesNotFit) ∨
        (p = .Up (.Sent (.Refused .SourceNotLocal)) ∧ why = .sourceNotLocal))
      (select : UdpSelectRun mem n u now s1 (some i))
      (split : tagged = earlier ++ (i, packet) :: later) (first : pendingAtRow i earlier = [])
      (behind : ∀ t ∈ tracked, t.occ.slot = i → 0 < t.pos)
      (dropped : ColdWildcardHeadDropped mem (cfgWithLive c₀ q.live) u u' n i fun pay m =>
        RetainedSendOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap pay m packet)
      (live : q'.live = q.live) (host : q'.res.udp.host = q.res.udp.host)
      (state : ColdWildcardManyTableState mem c₀ facts₀ n u'
        (l ++ [coldWildcardOrdinaryRefusal c₀ q packet why]) (h ++ pulled p) q' (earlier ++ later)
        (tracked.map (·.afterHead (cfgWithLive c₀ q.live) i)) none wcLog)
  /-- `t`, the first native entry of its row, is dropped. The ordinary run and
  history never held it, so they stay, and `p` carries its refusal. -/
  | wildcardRefused (t : ColdWildcardTracked) (s1 : UdpState) (before after : List ColdWildcardTracked)
      (answer : p = .Up (.Sent (.Refused .DoesNotFit)))
      (select : UdpSelectRun mem n u now s1 (some t.occ.slot))
      (split : tracked = before ++ t :: after) (head : t.pos = 0)
      (others : ∀ w ∈ before, w.occ.slot ≠ t.occ.slot)
      (behind : ∀ w ∈ after, w.occ.slot = t.occ.slot → 0 < w.pos)
      (unfit : ∀ len : Usize, len.val = t.occ.payload.length →
        fits_family t.occ.remote len u.size4_max u.size6_max = ok false)
      (dropped : ColdWildcardHeadDropped mem (cfgWithLive c₀ q.live) u u' n t.occ.slot fun pay m =>
        ∃ check, t.phase.queuedCheck = some check ∧ ColdWildcardEntryMatch t.occ check pay m)
      (state : ColdWildcardManyTableState mem c₀ facts₀ n u' l h q tagged
        ((before ++ after).map (·.afterHead (cfgWithLive c₀ q.live) t.occ.slot)) none wcLog)

end ColdWildcardManyPullOutcome

end StackGlue.Poll
