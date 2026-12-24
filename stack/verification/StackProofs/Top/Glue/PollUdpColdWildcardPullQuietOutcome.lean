import StackProofs.Top.Glue.PollUdpColdWildcardState

/-! # What `Udp.pull` leaves while a cold wildcard is queued and no SEND error is owed

`ColdWildcardPullQuietOutcome` lists the four native results:
- `quiet`: nothing is dequeued and nothing is reported;
- `waiting`: the wildcard is the head chosen, the host has no address of its
  family yet, and native code defers its row;
- `ordinaryRefused`: an ordinary head that can never go is dropped and
  reported, and the wildcard moves up one place when it was behind it;
- `wildcardRefused`: the wildcard itself is the head and does not fit, so native
  code drops it and reports `DoesNotFit`, and the ordinary relation holds. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- The phase a native recheck gives a queued wildcard. -/
def ColdWildcardOccurrence.recheckedPhase (occ : ColdWildcardOccurrence) (c : Cfg) : ColdWildcardPhase :=
  if coldWildcardFallbackOk occ.family c.s4 c.s6 then .syncedHeld else .unchecked

/-- The host has no interface address of this family. -/
def coldWildcardNoSource : ColdWildcardFamily → U32 → U128 → Prop
  | .v4, s4, _ => s4 = 0#u32
  | .v6, _, s6 => s6 = 0#u128

section ColdWildcardPullQuietOutcome

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsPq (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Row `i` is as it was, except for its deferral mark. -/
def UdpRowKept (mem : memory.Memory UM U P Rows Addr) (rows rows' : Rows) (i : Usize) : Prop :=
  ((uRowsPq mem).row rows i = ok none → (uRowsPq mem).row rows' i = ok none) ∧
  ∀ sock, (uRowsPq mem).row rows i = ok (some sock) →
    ∃ d, (uRowsPq mem).row rows' i = ok (some { sock with deferred := d })

/-- Only the rows and the sender selection fields may differ. -/
def UdpPullFrame (u u' : UdpState) : Prop :=
  u' = { u with rows := u'.rows, deferred_at := u'.deferred_at, turn := u'.turn, chosen := u'.chosen }

/-- The ordinary send `packet` refused with `why`, as the run records it. -/
def coldWildcardOrdinaryRefusal (c₀ : Cfg) (q : RunWithConfig) (packet : Udp.Host.PendingSend)
    (why : Udp.Host.SendRefusal) : RetainedUdpEvent :=
  .retainedRefuse (sendFactsOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap
    packet.request) packet.request packet.taken.source packet.ended why

/-- The answer `p` of the pull that drops the ordinary `packet`, first on row `i`:
the row, the native reason for `why`, and the packet's destination. -/
def UdpRefusalAnswer (p : layer.Pulled Ab) (i : Usize) (packet : Udp.Host.PendingSend)
    (why : Udp.Host.SendRefusal) : Prop :=
  ∃ destination, toAddress destination = packet.request.destination ∧
    ((p = .Up (.Unsent i .DoesNotFit destination) ∧ why = .doesNotFit) ∨
      (p = .Up (.Unsent i .SourceNotLocal destination) ∧ why = .sourceNotLocal))

/-- The result `(p, u')` of `Udp.pull` at `now` on `u`, whose queue at
`occ.slot` holds the tracked wildcard at `pos`. -/
inductive ColdWildcardPullQuietOutcome (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (u u' : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem) (q : RunWithConfig)
    (tagged : List (Usize × Udp.Host.PendingSend))
    (occ : ColdWildcardOccurrence) (pos : Nat) (phase : ColdWildcardPhase)
    (wcLog : List ColdWildcardEvent) (now : U64) (p : layer.Pulled Ab) : Prop where
  /-- Every queue and the history stay. -/
  | quiet (answer : p = .Nothing) (frame : UdpPullFrame u u')
      (rows : ∀ i, i.val < n.val → UdpRowKept mem u.rows u'.rows i)
      (state : ColdWildcardTableState mem c₀ facts₀ n u' l h q tagged occ pos phase wcLog)
  /-- The wildcard waits for an address: its row is deferred at `now` and stays queued. -/
  | waiting (answer : p = .Nothing) (frame : UdpPullFrame u u')
      (head : pos = 0) (unchecked : phase = .unchecked)
      (noSource : coldWildcardNoSource occ.family u.source4 u.source6)
      (chosen : u'.chosen = core.num.Usize.MAX)
      (deferral : now < core.num.U64.MAX → u'.deferred_at = now ∧
        ∃ sock, (uRowsPq mem).row u'.rows occ.slot = ok (some sock) ∧ sock.deferred = true)
      (rows : ∀ i, i.val < n.val → UdpRowKept mem u.rows u'.rows i)
      (state : ColdWildcardTableState mem c₀ facts₀ n u' l h q tagged occ pos phase wcLog)
  /-- `packet`, first on row `i`, is dropped and reported. On the wildcard's row
  the wildcard was behind it, and native code checks its source again. -/
  | ordinaryRefused (i : Usize) (earlier later : List (Usize × Udp.Host.PendingSend))
      (packet : Udp.Host.PendingSend) (why : Udp.Host.SendRefusal) (q' : RunWithConfig)
      (answer : UdpRefusalAnswer p i packet why)
      (frame : UdpPullFrame u u')
      (inside : i.val < n.val) (split : tagged = earlier ++ (i, packet) :: later)
      (first : pendingAtRow i earlier = []) (behind : i = occ.slot → 0 < pos)
      (live : q'.live = q.live) (host : q'.res.udp.host = q.res.udp.host)
      (rows : ∀ j, j.val < n.val → j ≠ i → UdpRowKept mem u.rows u'.rows j)
      (state : ColdWildcardTableState mem c₀ facts₀ n u'
        (l ++ [coldWildcardOrdinaryRefusal c₀ q packet why]) (h ++ pulled p) q' (earlier ++ later) occ
        (if i = occ.slot then pos - 1 else pos)
        (if i = occ.slot then occ.recheckedPhase (cfgWithLive c₀ q.live) else phase) wcLog)
  /-- The wildcard itself is dropped. The ordinary run and history never held it,
  so they stay, and `p` carries its refusal. -/
  | wildcardRefused (answer : p = .Up (.Unsent occ.slot .DoesNotFit occ.remote)) (frame : UdpPullFrame u u')
      (head : pos = 0)
      (unfit : ∀ len : Usize, len.val = occ.payload.length →
        fits_family occ.remote len u.size4_max u.size6_max = ok false)
      (rows : ∀ j, j.val < n.val → j ≠ occ.slot → UdpRowKept mem u.rows u'.rows j)
      (state : RetainedUdpBundleState mem c₀ facts₀ n u' l h q tagged)

end ColdWildcardPullQuietOutcome

end StackGlue.Poll
