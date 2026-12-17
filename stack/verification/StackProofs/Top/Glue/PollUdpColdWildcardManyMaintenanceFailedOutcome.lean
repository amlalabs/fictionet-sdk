import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietOutcome
import StackProofs.Top.Glue.PollUdpColdWildcardManySizeFrame
import UdpLayer.Effect.ResolutionFailure

/-! # What native UDP `failed_v6` does with any number of queued cold wildcards

`Layer.failed_v6` marks every socket that waits for `token`, then, if no SEND
error is owed, drops the head of the first such row and owes its report. A
tracked wildcard has no IPv6 lookup yet, so the dropped head is always an
ordinary packet, and a wildcard behind it moves down by one.

When a SEND error is owed the marked heads stay queued. If that error is a
wildcard's local refusal, the ordinary run holds a failed packet and no error,
which `ColdWildcardManyTableState.slotSound` excludes. `ColdWildcardManyOwingState`
is the table state with that clause asked for only when no error is owed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyFailedOutcome

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsFo (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `ColdWildcardManyTableState` in which failed heads may still be queued while
a SEND error is owed. -/
structure ColdWildcardManyOwingState (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (u : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend))
    (tracked : List ColdWildcardTracked)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)) : Prop where
  run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q
  kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h
  notUnfit : u.send_error = none ∨ u.send_error_at ≠ UNFIT
  body : ColdWildcardManyBody mem (cfgWithLive c₀ q.live) u q.res (ups (projectUdpHistory h))
    n tagged tracked refusal
  slotSound : u.send_error = none → q.res.ReportSlotSound

/-- The notice that the IPv6 lookup `token` failed, as an event of the ordinary run. -/
abbrev retainedFailedV6 (token : U64) : RetainedUdpEvent :=
  .configured (.pull (.base (.notice (.failed token.val))))

/-- A queued ordinary packet after that notice. -/
abbrev pendingAfterFailedV6 (token : U64) (entry : Usize × Udp.Host.PendingSend) :
    Usize × Udp.Host.PendingSend :=
  (entry.1, { entry.2 with resolution := entry.2.resolution.recordFailure token.val })

/-- The native result `next` of `failed_v6` for `token` on the state `s`, whose
queues hold the ordinary packets `tagged` and the wildcards `tracked`. -/
inductive ColdWildcardManyFailedOutcome (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (s next : UdpState) (token : U64)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem) (q : RunWithConfig)
    (tagged : List (Usize × Udp.Host.PendingSend)) (tracked : List ColdWildcardTracked)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)) : Prop
  /-- No entry leaves its queue: a SEND error is already owed, or no socket
  waits for `token`. -/
  | marked
      (stays : s.send_error ≠ none ∨ ∀ i sock, (uRowsFo mem).row s.rows i = ok (some sock) →
        sock.wait_v6 ≠ .Resolving token)
      (fields : next = { s with rows := next.rows })
      (rows : UdpEverySocket mem (markResolutionFailed token) s.rows next.rows)
      (state : ColdWildcardManyOwingState mem c₀ facts₀ n next (l ++ [retainedFailedV6 token])
        (h ++ [.failed token.val])
        { q with res := { q.res with
            pending := Udp.Host.recordResolutionFailure token.val q.res.pending } }
        (tagged.map (pendingAfterFailedV6 token)) tracked refusal)
  /-- `packet`, the head of row `i`, leaves its queue. Row `i` is the first that
  waits for `token`. Its later entries, their order and their octets stay. -/
  | dropped (i : Usize) (sock : Socket U P) (tx' : Queue U P) (m : Meta) (rest : List Meta)
      (met : Slice Meta) (pay : Slice U8)
      (earlier later : List (Usize × Udp.Host.PendingSend)) (packet : Udp.Host.PendingSend)
      (free : s.send_error = none) (noRefusal : refusal = none) (inside : i.val < n.val)
      (read : (uRowsFo mem).row s.rows i = ok (some sock)) (waits : sock.wait_v6 = .Resolving token)
      (first : ∀ j sk, j.val < i.val → (uRowsFo mem).row s.rows j = ok (some sk) →
        sk.wait_v6 ≠ .Resolving token)
      (split : tagged = earlier ++ (i, packet) :: later) (head : pendingAtRow i earlier = [])
      (waiting : packet.resolution = .waiting token.val)
      (sent : RetainedSendOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap
        pay.val m packet)
      (behind : ∀ t ∈ tracked, t.occ.slot = i → 0 < t.pos)
      (before : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: rest) met pay)
      (after : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst tx' rest met pay)
      (fields : next = { s with
        rows := next.rows, send_error := some .AddressUnreachable6, send_error_at := i })
      (count : (uRowsFo mem).count next.rows = (uRowsFo mem).count s.rows)
      (rowAt : (uRowsFo mem).row next.rows i = ok (some { sock with tx := tx', wait_v6 := .None }))
      (rowOther : ∀ j, j ≠ i → (uRowsFo mem).row next.rows j = do
        let place ← (uRowsFo mem).row s.rows j
        ok (place.map (markResolutionFailed token)))
      (state : ColdWildcardManyOwingState mem c₀ facts₀ n next
        (l ++ [retainedFailedV6 token, .configured (.pull (.base .refill))])
        (h ++ [.failed token.val])
        { q with res := (coldWildcardRunWith q.res
            ((earlier ++ later).map (pendingAfterFailedV6 token)) (q.res.udp.host.sent + 1)
            [.addressUnreachable6]) }
        ((earlier ++ later).map (pendingAfterFailedV6 token))
        (coldWildcardAfterDrops (coldWildcardOneGone i) (tracked.map (·.settled))) none)

end ColdWildcardManyFailedOutcome

end StackGlue.Poll
