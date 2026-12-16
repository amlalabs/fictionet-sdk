import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingState
import StackProofs.Top.Glue.PollUdpExplicitSourceRecheckEntry
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEntry

/-! # Queued public SENDs that are not yet ordinary packets

A public `send_slice` queues two kinds of entry that `RetainedSendOf` does not
describe:
- a wildcard, whose local address is zero;
- a datagram from a nonzero local address the host may not hold. Its source
  check is the literal native one: `.Unchecked` until a native check reads it,
  then `.Held` or `.Withdrawn`.

`PublicSourceEntry` is either one, at its row and its index in that row's native
FIFO. Three things stay apart: the Don't Fragment mode the caller asked for
(`df` of the occurrence), the kind of source, and how far its check has come. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- A queued datagram from a nonzero source, its index in its row's native FIFO,
and the native source check its entry carries. -/
structure ExplicitUdpTracked where
  occ : ExplicitUdpOccurrence
  pos : Nat
  check : SourceCheck

/-- What the check of a queued entry says of the host at `c`. An unchecked
entry says nothing. -/
def ExplicitUdpTracked.QueuedPhase (t : ExplicitUdpTracked) (c : Cfg) : Prop :=
  match t.check with
  | .Unchecked => True
  | .Held => toAddress t.occ.source ∈ hostAddressesOf c
  | .Withdrawn => toAddress t.occ.source ∉ hostAddressesOf c
  | _ => False

theorem ExplicitUdpTracked.QueuedPhase.named {t : ExplicitUdpTracked} {c : Cfg} (h : t.QueuedPhase c) :
    NamedCheck t.check := by
  obtain ⟨_, _, check⟩ := t
  cases check with
  | Unchecked => exact .inl rfl
  | Held => exact .inr (.inl rfl)
  | Withdrawn => exact .inr (.inr rfl)
  | Unspecified | Revoked => exact h.elim

/-- The datagram of a queued entry, whatever its check. -/
inductive PublicSourceOccurrence where
  | wildcard (occ : ColdWildcardOccurrence)
  | named (occ : ExplicitUdpOccurrence)
  /-- It was queued from 0.0.0.0 under a permission, to any remote. -/
  | bootstrap (occ : BootstrapUdpOccurrence)

def PublicSourceOccurrence.slot : PublicSourceOccurrence → Usize
  | .wildcard occ => occ.slot
  | .named occ => occ.slot
  | .bootstrap occ => occ.slot

/-- Whether it goes to an IPv6 remote, so that Link may have to resolve a hop. -/
def PublicSourceOccurrence.isV6 : PublicSourceOccurrence → Prop
  | .wildcard occ => occ.family = .v6
  | .named occ => ∃ o, occ.remote = .V6 o
  | .bootstrap _ => False

def PublicSourceOccurrence.remote : PublicSourceOccurrence → addresses.Address
  | .wildcard occ => occ.remote
  | .named occ => occ.remote
  | .bootstrap occ => .V4 occ.remote

def PublicSourceOccurrence.srcPort : PublicSourceOccurrence → U16
  | .wildcard occ => occ.srcPort
  | .named occ => occ.srcPort
  | .bootstrap occ => occ.srcPort

def PublicSourceOccurrence.dstPort : PublicSourceOccurrence → U16
  | .wildcard occ => occ.dstPort
  | .named occ => occ.dstPort
  | .bootstrap occ => occ.dstPort

def PublicSourceOccurrence.hop : PublicSourceOccurrence → Option U8
  | .wildcard occ => occ.hop
  | .named occ => occ.hop
  | .bootstrap occ => occ.hop

def PublicSourceOccurrence.df : PublicSourceOccurrence → fictionet_interface_datagrams.DfMode
  | .wildcard occ => occ.df
  | .named occ => occ.df
  | .bootstrap occ => occ.df

def PublicSourceOccurrence.payload : PublicSourceOccurrence → List U8
  | .wildcard occ => occ.payload
  | .named occ => occ.payload
  | .bootstrap occ => occ.payload

/-- Only a datagram from 0.0.0.0 goes out while the host acquires its address. -/
def PublicSourceOccurrence.initializing : PublicSourceOccurrence → Bool
  | .wildcard _ | .named _ => false
  | .bootstrap _ => true

/-- A queued entry outside the ordinary run. -/
inductive PublicSourceEntry where
  | wildcard (t : ColdWildcardTracked)
  | named (t : ExplicitUdpTracked)
  | bootstrap (t : BootstrapUdpTracked)
  /-- `send_written` queued it with the check `.Held` that `send_room` had read. No
  native check has read it since, so it says nothing of the host now. -/
  | late (occ : PublicSourceOccurrence) (pos : Nat)

def PublicSourceEntry.occ : PublicSourceEntry → PublicSourceOccurrence
  | .wildcard t => .wildcard t.occ
  | .named t => .named t.occ
  | .bootstrap t => .bootstrap t.occ
  | .late occ _ => occ

def PublicSourceEntry.slot (e : PublicSourceEntry) : Usize := e.occ.slot

def PublicSourceEntry.pos : PublicSourceEntry → Nat
  | .wildcard t => t.pos
  | .named t => t.pos
  | .bootstrap t => t.pos
  | .late _ pos => pos

/-- The native entry of a late one: marked `.Held`. One from 0.0.0.0 is never late. -/
def PublicSourceOccurrence.LateMatch (occ : PublicSourceOccurrence) (pay : List U8) (m : Meta) : Prop :=
  match occ with
  | .wildcard occ => ColdWildcardEntryMatch occ .Held pay m
  | .named occ => ExplicitUdpEntry occ .Held pay m
  | .bootstrap _ => False

/-- The native entry `m` over the octets `pay` is this one, with its check. -/
def PublicSourceEntry.Match (e : PublicSourceEntry) (pay : List U8) (m : Meta) : Prop :=
  match e with
  | .wildcard t => ∃ check, t.phase.queuedCheck = some check ∧ ColdWildcardEntryMatch t.occ check pay m
  | .named t => ExplicitUdpEntry t.occ t.check pay m
  | .bootstrap t => BootstrapUdpEntry t.occ t.check pay m
  | .late occ _ => occ.LateMatch pay m

/-- What the phase of the entry says of the host. -/
def PublicSourceEntry.QueuedPhase (e : PublicSourceEntry) (c : Cfg) (chosen : Usize)
    (err : Option fictionet_interface_datagrams.SendRefusal) : Prop :=
  match e with
  | .wildcard t => t.QueuedPhase c chosen err
  | .named t => t.QueuedPhase c
  | .bootstrap _ => c.boot = .Acquiring
  | .late .. => True

theorem PublicSourceEntry.Match.octets {e : PublicSourceEntry} {pay pay' : List U8} {m : Meta}
    (h : e.Match pay m) (same_ : octetsOf pay' m = octetsOf pay m) : e.Match pay' m := by
  cases e with
  | wildcard t =>
    obtain ⟨check, checked, entry⟩ := h
    exact ⟨check, checked, { entry with octetsEq := same_.trans entry.octetsEq }⟩
  | named t =>
    have entry : ExplicitUdpEntry t.occ t.check pay m := h
    exact ({ entry with octetsEq := same_.trans entry.octetsEq } : ExplicitUdpEntry t.occ t.check pay' m)
  | bootstrap t =>
    have entry : BootstrapUdpEntry t.occ t.check pay m := h
    exact ({ entry with octetsEq := same_.trans entry.octetsEq } : BootstrapUdpEntry t.occ t.check pay' m)
  | late occ pos =>
    cases occ with
    | wildcard occ =>
      have entry : ColdWildcardEntryMatch occ .Held pay m := h
      exact ({ entry with octetsEq := same_.trans entry.octetsEq } : ColdWildcardEntryMatch occ .Held pay' m)
    | named occ =>
      have entry : ExplicitUdpEntry occ .Held pay m := h
      exact ({ entry with octetsEq := same_.trans entry.octetsEq } : ExplicitUdpEntry occ .Held pay' m)
    | bootstrap _ => exact False.elim h

theorem ExplicitUdpEntry.not_bootstrap {occ : ExplicitUdpOccurrence} {sc : SourceCheck} {pay : List U8} {m : Meta}
    (entry : ExplicitUdpEntry occ sc pay m) (named : NamedCheck sc) : ¬ IsBootstrapMeta m := by
  rintro ⟨_, _, _, _, _, is_, two⟩
  rw [entry.entryEq] at is_
  injection is_ with _ is_
  rcases named with n | n | n <;> rcases two with z | z <;> rw [← is_, n] at z <;> cases z

/-- The native entry of a wildcard or a named source was not queued under a
permission. -/
theorem PublicSourceEntry.Match.not_bootstrap {e : PublicSourceEntry} {pay : List U8} {m : Meta} {c : Cfg}
    {chosen : Usize} {err : Option fictionet_interface_datagrams.SendRefusal} (phase : e.QueuedPhase c chosen err)
    (match_ : e.Match pay m) (other : ∀ t, e ≠ .bootstrap t) : ¬ IsBootstrapMeta m := by
  rintro ⟨_, _, _, _, _, entry, two⟩
  cases e with
  | bootstrap t => exact other t rfl
  | late occ _ =>
    obtain ⟨_, _, _, _, is_⟩ : ∃ port tos hop df, m.entry = .Outbound port .Held tos hop df := by
      cases occ with
      | wildcard _ => exact ⟨_, _, _, _, ColdWildcardEntryMatch.entryEq match_⟩
      | named _ => exact ⟨_, _, _, _, ExplicitUdpEntry.entryEq match_⟩
      | bootstrap _ => exact False.elim match_
    rw [entry] at is_
    injection is_ with _ is_
    rcases two with z | z <;> rw [z] at is_ <;> cases is_
  | wildcard t =>
    obtain ⟨check, checked, is_⟩ := match_
    have e' := is_.entryEq
    rw [entry] at e'
    injection e' with _ e'
    subst e'
    cases p : t.phase <;> rw [p] at checked <;> simp only [ColdWildcardPhase.queuedCheck] at checked <;>
      rcases two with rfl | rfl <;> cases checked
  | named t =>
    have is_ : ExplicitUdpEntry t.occ t.check pay m := match_
    have e' := is_.entryEq
    rw [entry] at e'
    injection e' with _ e'
    have named : NamedCheck t.check := ExplicitUdpTracked.QueuedPhase.named phase
    rcases named with n | n | n <;> rcases two with z | z <;> rw [← e', z] at n <;> cases n

/-- Index `k` of row `i`'s native FIFO holds one of `entries`. -/
def publicSourceAt (entries : List PublicSourceEntry) (i : Usize) (k : Nat) : Bool :=
  entries.any fun e => decide (e.slot = i ∧ e.pos = k)

/-- The native entries of row `i` from index `k` on that are ordinary, in FIFO
order. -/
def publicOrdinaryFrom (entries : List PublicSourceEntry) (i : Usize) (k : Nat) (es : List Meta) : List Meta :=
  ((es.zipIdx k).filter fun e => !publicSourceAt entries i e.2).map Prod.fst

theorem publicSourceAt_iff {entries : List PublicSourceEntry} {i : Usize} {k : Nat} :
    publicSourceAt entries i k = true ↔ ∃ e ∈ entries, e.slot = i ∧ e.pos = k := by
  simp [publicSourceAt]

theorem publicSourceAt_congr {entries entries' : List PublicSourceEntry} {i : Usize}
    (same_ : ∀ e, e.slot = i → (e ∈ entries' ↔ e ∈ entries)) (k : Nat) :
    publicSourceAt entries' i k = publicSourceAt entries i k := by
  rw [Bool.eq_iff_iff, publicSourceAt_iff, publicSourceAt_iff]
  exact ⟨fun ⟨e, h, s, p⟩ => ⟨e, (same_ e s).mp h, s, p⟩, fun ⟨e, h, s, p⟩ => ⟨e, (same_ e s).mpr h, s, p⟩⟩

theorem publicOrdinaryFrom_congr {entries entries' : List PublicSourceEntry} {i : Usize} {k : Nat}
    {es : List Meta}
    (same_ : ∀ j, k ≤ j → j < k + es.length → publicSourceAt entries' i j = publicSourceAt entries i j) :
    publicOrdinaryFrom entries' i k es = publicOrdinaryFrom entries i k es := by
  unfold publicOrdinaryFrom
  congr 1
  refine List.filter_congr fun e he => ?_
  obtain ⟨lo, hi, _⟩ := List.mem_zipIdx he
  rw [same_ e.2 lo hi]

theorem publicOrdinaryFrom_append (entries : List PublicSourceEntry) (i : Usize) (k : Nat)
    (es later : List Meta) :
    publicOrdinaryFrom entries i k (es ++ later) =
      publicOrdinaryFrom entries i k es ++ publicOrdinaryFrom entries i (k + es.length) later := by
  simp [publicOrdinaryFrom, List.zipIdx_append]

theorem publicOrdinaryFrom_one {entries : List PublicSourceEntry} {i : Usize} {k : Nat} (m : Meta) :
    publicOrdinaryFrom entries i k [m] = if publicSourceAt entries i k then [] else [m] := by
  cases h : publicSourceAt entries i k <;> simp [publicOrdinaryFrom, h]

theorem mem_of_publicOrdinaryFrom {entries : List PublicSourceEntry} {i : Usize} {k : Nat} {es : List Meta}
    {m : Meta} (h : m ∈ publicOrdinaryFrom entries i k es) : m ∈ es := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  obtain ⟨_, _, hEq⟩ := List.mem_zipIdx (List.mem_filter.mp he).1
  rw [hEq]; exact List.getElem_mem _

theorem publicSourceAt_wildcards (tracked : List ColdWildcardTracked) (i : Usize) (k : Nat) :
    publicSourceAt (tracked.map .wildcard) i k = coldWildcardAt tracked i k := by
  rw [publicSourceAt, List.any_map]; rfl

theorem publicOrdinaryFrom_wildcards (tracked : List ColdWildcardTracked) (i : Usize) (k : Nat)
    (es : List Meta) :
    publicOrdinaryFrom (tracked.map .wildcard) i k es = coldWildcardOrdinaryFrom tracked i k es := by
  simp [publicOrdinaryFrom, coldWildcardOrdinaryFrom, publicSourceAt_wildcards]

end StackGlue.Poll
