import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryState
import StackProofs.Top.Glue.PollUdpColdWildcardAppendNative

/-! # What an accepted public `send_slice` adds to the history

`PublicSendStep` has one case for each kind of entry native code queues. None of
them asks the caller for anything: the case is read off the returned call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The log's record of the send native code read as `row`, `entry`, `loc`, `sc`. -/
def publicUdpSendOf {U P : Type} (slot : Usize) (row : Socket U P) (entry : sockets.UdpEntry)
    (to_ : sockets.udp.UdpTo) (data : Slice U8) (loc : addresses.Address) (sc : SourceCheck) : PublicUdpSend :=
  ⟨slot, to_, row.port, data.val, entry.hop_limit, entry.df_mode, loc, sc⟩

/-- The wildcard `occ` is this send. -/
structure ColdWildcardOccurrence.Sends (occ : ColdWildcardOccurrence) (s : PublicUdpSend) : Prop where
  slot : occ.slot = s.slot
  source : coldWildcardZeroAddr occ.family = s.source
  remote : occ.remote = s.to_.remote.address
  srcPort : occ.srcPort = s.srcPort
  dstPort : occ.dstPort = s.to_.remote.port
  hop : occ.hop = s.hop
  df : occ.df = s.df
  payload : occ.payload = s.data
  /-- It was not accepted under the permission to send from 0.0.0.0. -/
  check : s.check ≠ .Unspecified

/-- The datagram `occ` from a named source is this send. -/
structure ExplicitUdpOccurrence.Sends (occ : ExplicitUdpOccurrence) (s : PublicUdpSend) : Prop where
  slot : occ.slot = s.slot
  source : occ.source = s.source
  remote : occ.remote = s.to_.remote.address
  srcPort : occ.srcPort = s.srcPort
  dstPort : occ.dstPort = s.to_.remote.port
  hop : occ.hop = s.hop
  df : occ.df = s.df
  payload : occ.payload = s.data
  /-- It was not accepted under the permission to send from 0.0.0.0. -/
  check : s.check ≠ .Unspecified

/-- `after` is `history` after the accepted send `s`, whose entry is at index
`pos` of its row. `c` is the configuration native code checked sources at. -/
inductive PublicSendStep (facts₀ : Udp.Host.Facts) (c₀ : Cfg) (c : Cfg) (len : Usize)
    (history : PublicSourceHistory) (s : PublicUdpSend) (pos : Nat) : PublicSourceHistory → Prop
  /-- The source is one of the host's and the datagram fits: an ordinary SEND of
  the model, with the DF mode the caller asked for. -/
  | ordinary (q : RunWithConfig) (live : cfgWithLive c₀ q.live = c) (check : s.check = .Held)
      (nonzero : (toAddress s.source).zero = false) (host : toAddress s.source ∈ hostAddressesOf c)
      (fits : fits_family s.to_.remote.address len c.z4 c.z6 = ok true) :
      PublicSendStep facts₀ c₀ c len history s pos
        (history.next [nativeReadyTake facts₀ c₀ q s.packet]
          (.send s :: (publicUdpReadySendItems s.packet).map .model) history.entries history.refusal history.lookups)
  | wildcard (occ : ColdWildcardOccurrence) (sends : occ.Sends s) (check : s.check = .Unchecked) :
      PublicSendStep facts₀ c₀ c len history s pos
        (history.next [] [.send s, .source (.wildcard (.enqueueUnchecked occ pos))]
          (history.entries ++ [.wildcard ⟨occ, pos, .unchecked⟩]) history.refusal history.lookups)
  /-- The row's check was already `.Held`: the host had an interface source in
  the family then. -/
  | wildcardHeld (occ : ColdWildcardOccurrence) (sends : occ.Sends s) (check : s.check = .Held)
      (held : coldWildcardFallbackOk occ.family c.s4 c.s6 = true) :
      PublicSendStep facts₀ c₀ c len history s pos
        (history.next [] [.send s, .source (.enqueueHeld occ pos (coldWildcardResolvedAddr occ.family c.s4 c.s6))]
          (history.entries ++ [.wildcard ⟨occ, pos, .syncedHeld⟩]) history.refusal history.lookups)
  /-- The source is nonzero and native code did not check it, or checked it but
  the datagram is larger than IP sends now. -/
  | named (occ : ExplicitUdpOccurrence) (sends : occ.Sends s)
      (why : s.check = .Unchecked ∨ s.check = .Held ∧
        fits_family s.to_.remote.address len c.z4 c.z6 = ok false) :
      PublicSendStep facts₀ c₀ c len history s pos
        (history.next [] [.send s, .source (.named (.enqueue occ pos s.check))]
          (history.entries ++ [.named ⟨occ, pos, s.check⟩]) history.refusal history.lookups)

section Ahead

variable {UM U P Rows Addr : Type}
private abbrev uRowsPa (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `e` is the same datagram before and after, at the same index. Its row kept its lookup and every older entry, and may hold more behind. -/
def PublicSourceEntry.KeptAhead (mem : memory.Memory UM U P Rows Addr) (before after : Rows)
    (e : PublicSourceEntry) : Prop :=
  ∃ old new es more waited met met' m m', ∃ pay pay' : Slice U8,
    (uRowsPa mem).row before e.slot = ok (some old) ∧ (uRowsPa mem).row after e.slot = ok (some new) ∧
    new.wait_v6 = old.wait_v6 ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      old.tx es met pay ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      new.tx (waited ++ more) met' pay' ∧
    es[e.pos]? = some m ∧ waited[e.pos]? = some m' ∧ e.Match pay.val m ∧ e.Match pay'.val m'

end Ahead

end StackGlue.Poll
