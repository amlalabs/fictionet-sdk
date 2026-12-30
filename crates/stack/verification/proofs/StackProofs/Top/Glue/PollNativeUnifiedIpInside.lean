import StackProofs.Top.Glue.InsidePlace
import StackProofs.Top.Glue.OwesStay
import StackProofs.Top.Glue.PollInsideRecord

/-! # IP while what stays inside the host is taken in

Between two packets that the host sends itself IP owes messages to its own addresses, which cross no link: no next hop is asked of
them. `IpInsideRel` is IP's relation without that part. It follows from the relation of a boundary, and gives it back once no
message owed is for the host itself. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {lm : _root_.Link.Calls.LinkMemory} {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s s' : StackDriven.IpState im} {l₀ l l' : List IpNativeRoutedEv} {h h' : List IpEv} {st : IpEvolvedState} {now : U64}
  {was was' : StackAccept.Turning} {but but' : List UInt8 → Prop}

/-- More messages owed may be ones that a packet inside the host asked for. -/
theorem IpNativeUnifiedAt.forget (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but)
    (more : ∀ b, but b → but' b) : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but' :=
  { atSt with hops := fun plain f inside owed => (atSt.hops plain f inside owed).imp_left (more _)
              control := { atSt.control with own := atSt.control.own.imp fun _ _ => more _ } }

/-- What the host owes while it takes in what it sent itself: when `errsOnly`, it owes itself only errors about UDP datagrams. What
it owes that is not for itself is `older`. -/
structure OwesInside (errsOnly : Prop) (older : List StackBoundary.Frame → Prop) (c₀ : Config) (st : IpEvolvedState) (t : Nat) :
    Prop where
  errs : errsOnly → OnlyErrors c₀ st t
  away : older (owedAway c₀ st t)

/-- IP at its log and its history, while the host takes in at the time `now` what it sent itself. The next hop of an IPv4 message
owed is read, and its length known, only where the message is not for the host itself. -/
def IpInsideRel (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix) (ctor : Whole.State → Prop)
    (now : Nat) (errsOnly : Prop) (older : List StackBoundary.Frame → Prop) (s : StackDriven.IpState im) (l : List IpNativeRoutedEv)
        (h : List IpEv) : Prop :=
  ∃ c e4 e6 r4 r6 st, IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st .none
    (fun b => st.ToSelf c₀ now (aimOf b)) ∧ OwesInside errsOnly older c₀ st now

theorem IpNativeUnifiedAt.inside {t : Nat} {older : List StackBoundary.Frame → Prop}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (start : older (owedAway c₀ st t)) : IpInsideRel c₀ e4₀ g4 g6 six₀ ctor t False older s l h :=
  ⟨_, _, _, _, _, _, atSt.forget fun _ none_ => none_.elim, False.elim, start⟩

/-- What a call inside the host put on the record, in that relation. -/
theorem OnRecordAt.inside {q : Whole.State} (before : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but')
    (on : OnRecordAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 l₀ l' st now s' h' q .none but)
    (aims : ∀ b, but b → st.ToSelf c₀ now.val (aimOf b)) {errsOnly : Prop} {older : List StackBoundary.Frame → Prop}
        (owes : OwesInside errsOnly older c₀ { st with q } now.val) :
    ∃ es, IpInsideRel c₀ e4₀ g4 g6 six₀ ctor now.val errsOnly older s' (l' ++ es) h' ∧ CameOn c₀ e4₀ g4 g6 six₀ l₀ l' es now :=
  let ⟨_, table, es, record, came⟩ := on
  ⟨es, ⟨_, _, _, _, _, _, record.forget fun b is => (before.same_self record table).mpr (aims b is), owes⟩, came⟩

/-- The host stays on the device it started with. -/
theorem IpNativeUnifiedAt.loopback_eq (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) :
    s.host.config.loopback = c₀.loopback := by rw [atSt.inv.cfgEq, atSt.cfgBase]

/-- A message owed to the host itself finds its place behind the slots. -/
theorem IpNativeUnifiedAt.owed_finds_place {s : stackOn! lm im}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s.ip l h st was but)
    {place : Usize} (first : fictionet_stack.tx.Stack.first_owed_inside lm.mem im.mem s = ok place)
        (owed : place ≠ s.ip.host.icmp.len)
    {bytes : Slice U8} (read : icmp.Icmp.bytes_at (ipMem im) s.ip.host.icmp place = ok bytes) :
    ∃ start stop, reasm.Reassembly.local_scratch (ipMem im) s.ip.reasm bytes.len = ok (some start) ∧ start + bytes.len = ok stop ∧
      ∀ octets, im.reassemblyRef.as_ref s.ip.reasm.memory = ok octets → stop.val ≤ octets.length := by
  obtain ⟨_, medium, apart⟩ := first_owed_inside_apart first owed
  obtain ⟨_, found, -, where_⟩ := first_owed_inside_reads atSt.routedAt medium apart
  cases Library.ok_inj (first.symm.trans found)
  obtain ⟨_, message, -⟩ := where_.resolve_left owed
  obtain ⟨_, found, -, short⟩ := message.bytes_run atSt.inv.icmpCountHalf
  cases Library.ok_inj (read.symm.trans found)
  rw [atSt.inv.icmpSizeData] at short
  exact atSt.routedAt.finds_place (by rw [Slice.len_val]; omega)

/-- **Once nothing owed is for the host itself**, IP is as at a boundary. -/
theorem IpNativeUnifiedAt.settled {t : Nat} (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st .none
      fun b => st.ToSelf c₀ t (aimOf b))
    (none_ : ∀ f ∈ st.q.owed.dropWhile laterFragment, ¬ st.ToSelf c₀ t (frameKey f).destination) : IpNativeUnifiedRel c₀ e4₀ g4 g6
        six₀ ctor s l h := by
  exact ⟨_, _, _, _, _, _, { atSt with
    hops := fun plain f inside owed => (atSt.hops plain f inside owed).imp_left (none_ f inside)
    control := { atSt.control with own := atSt.control.own.imp none_ } }⟩

/-- **The stack finds no message owed to the host itself**, or IP owes nothing: IP is as at a boundary, and what
it owes is `older`. The device does not bring every packet back. -/
theorem IpInsideRel.settled {s : stackOn! lm im} {errsOnly : Prop} {older : List StackBoundary.Frame → Prop}
    (rel : IpInsideRel c₀ e4₀ g4 g6 six₀ ctor s.ip.host.now.val errsOnly older s.ip l h)
    {away : Bool} (medium : fictionet_stack.Stack.is_ip_medium lm.mem im.mem s = ok away)
        (apart : (s.ip.host.config.loopback && away) = false)
    (none_ : s.ip.host.icmp.len.val = 0 ∨ fictionet_stack.tx.Stack.first_owed_inside lm.mem im.mem s = ok s.ip.host.icmp.len) :
    IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s.ip l h ∧ OwesOf older s.ip := by
  obtain ⟨_, _, _, _, _, st, atSt, owes⟩ := rel
  suffices apart_ : ∀ f ∈ st.q.owed.dropWhile laterFragment, ¬ st.ToSelf c₀ s.ip.host.now.val (frameKey f).destination from
    ⟨atSt.settled apart_, _, atSt.inv.owed, owedAway_all apart_ ▸ owes.away⟩
  rcases none_ with none_ | none_
  · rw [atSt.inv.owed.nil_iff.mpr none_]; nofun
  obtain ⟨_, found, before, -⟩ := first_owed_inside_reads atSt.routedAt medium apart
  cases Library.ok_inj (none_.symm.trans found)
  exact owed_destinations atSt.inv.owed (P := fun to_ => ¬ IpEvolvedState.ToSelf c₀ _ _ to_) before

end StackGlue.Poll
