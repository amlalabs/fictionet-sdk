import DhcpEngine.Effect.BroadcastAddress
import DhcpEngine.Effect.Returns.Coverage
import DhcpEngine.Effect.Returns.Above
import DhcpEngine.Effect.Client.Same
import DhcpEngine.Effect.Client.InformAck
import DhcpEngine.Effect.Client.Configure
import DhcpEngine.Effect.Client.VendorNotices
import DhcpEngine.Effect.Client.VendorRecognized

/-! # Recognizing vendors and assembling an acknowledged configuration -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect

set_option autoImplicit false

namespace DhcpReturns

variable {A B M O Q V W S E : Type} {read : core.convert.AsRef B (Slice U8)}
    {cl : core.clone.Clone B} {inst : Memory M B O Q V W S} {source : Entropy E}

local notation "State" => Client B M O Q V W S

variable {c : Client B M O Q V W S} {n : Nat}

open DhcpEngineClient

private theorem listed_returns (vals : Slice U8) (vs : Slice server.config.Span) (x : Slice U8)
    (found : Bool) (i : Usize) : Returns (listed_loop vals vs x found i) := by
  rw [listed_loop]
  split
  next more =>
    have lt : i.val < vs.val.length := more
    obtain ⟨s, sub, -⟩ := span_octets_spec vals (vs.val[i.val]'lt)
    obtain ⟨j, inc, jv⟩ := index_next vs i more
    rw [DhcpEncode.slice_idx vs i lt, bind_ok, sub, bind_ok, same_u8_eq, bind_ok, inc, bind_ok]
    exact listed_returns vals vs x _ j
  · exact ⟨_, rfl⟩
termination_by vs.val.length - i.val
decreasing_by scalar_tac

theorem recognized_returns (ops : Supplied read cl inst) (h : Bounds c n) (m : Received B) :
    ReadResult n (Client.vendor_recognized read cl inst c m) := by
  obtain ⟨⟨l, s⟩, ran, hs⟩ := locate_client ops h m 60#u8
  obtain ⟨vals, values⟩ := ops.values s.values
  obtain ⟨vs, vendors⟩ := ops.vendors s.vendors
  have check (x : Slice U8) : Returns (listed vals vs x) :=
    listed_returns vals vs x false 0#usize
  simp only [Client.vendor_recognized, ran, bind_ok, uncurry_apply_pair, values, vendors]
  cases l with
  | Absent | NoRoom =>
    cases s.config.vendor_class with
    | none => exact ⟨_, rfl, hs⟩
    | some v =>
      obtain ⟨x, sub, -⟩ := span_octets_spec vals v
      obtain ⟨b, run⟩ := check x
      simp only [sub, run, bind_ok]
      exact ⟨_, rfl, hs⟩
  | At pos k =>
    obtain ⟨buf, view⟩ := ops.payload m.payload
    obtain ⟨o, get⟩ := option_bytes_returns buf pos k
    simp only [view, get, bind_ok]
    cases o with
    | none => exact ⟨_, rfl, hs⟩
    | some x =>
      obtain ⟨b, run⟩ := check x
      simp only [run, bind_ok]
      exact ⟨_, rfl, hs⟩
  | Held k =>
    obtain ⟨buf, view⟩ := ops.scratch s.scratch
    obtain ⟨o, get⟩ := option_bytes_returns buf 0#usize k
    simp only [view, get, bind_ok]
    cases o with
    | none => exact ⟨_, rfl, hs⟩
    | some x =>
      obtain ⟨b, run⟩ := check x
      simp only [run, bind_ok]
      exact ⟨_, rfl, hs⟩

theorem vendor_returns (ops : Supplied read cl inst) (h : Bounds c n) (m : Received B) :
    Finishes n (Client.vendor_notices read cl inst c m) := by
  obtain ⟨⟨b, s⟩, ran, hs⟩ := parameter_returns ops h m 43#u8
  obtain ⟨⟨okClass, t⟩, run, ht⟩ := recognized_returns ops hs m
  cases v : c.config.vendor_class with
  | none => rw [Client.vendor_notices, v]; exact ⟨_, rfl, h⟩
  | some k =>
    cases b <;> cases okClass <;> simp only [Client.vendor_notices, v, ran, run, bind_ok,
      uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    all_goals first | exact notice_returns ops hs _ | exact notice_returns ops ht _ | exact ⟨_, rfl, ht⟩

theorem configure_returns (ops : Supplied read cl inst) (h : Bounds c n) (m : Received B)
    (a : core.net.ip_addr.Ipv4Addr) :
    ReadResult n (Client.configure read cl inst c m a) := by
  obtain ⟨⟨v, s⟩, run, hs⟩ := recognized_returns ops h m
  obtain ⟨vals, view⟩ := ops.values s.values
  obtain ⟨xs, sub, -⟩ := span_octets_spec vals s.config.defaults
  obtain ⟨⟨sc, back⟩, borrow⟩ := ops.writeScratch s.scratch
  obtain ⟨⟨cs, out⟩, cov⟩ := covered_returns ops.payload s.index m v xs s.host_rows sc
  obtain ⟨⟨b, t⟩, ran, ht⟩ := parameter_returns ops
    (c := { s with scratch := back out }) (n := n) (by exact hs) m 28#u8
  obtain ⟨⟨o, u⟩, get, hu⟩ := (mask_returns ops ht m).1
  obtain ⟨copy, clone⟩ := clone_received ops.clone m
  simp only [Client.configure, run, view, sub, borrow, cov, ran, get, clone, bind_ok,
    uncurry_apply_pair]
  split
  · simp only [bind_ok, uncurry_apply_pair]; exact ⟨_, rfl, ht⟩
  · split
    · simp only [bind_ok, uncurry_apply_pair]; exact ⟨_, rfl, ht⟩
    · cases o <;> simp only [broadcast_of_eq, bind_ok, uncurry_apply_pair] <;>
        exact ⟨_, rfl, hu⟩

theorem inform_returns (ops : Supplied read cl inst) (h : Bounds c n) (m : Received B) :
    Finishes n (Client.inform_ack read cl inst c m) := by
  rw [Client.inform_ack]
  refine Finishes.bind (vendor_returns ops (n := n) ?_ _) ?_
  · exact { h with delay := by change (0#u64).val ≤ _; scalar_tac }
  intro s hs
  cases addr : s.inform_address <;> simp only
    [DhcpAddress.unspecified_eq, bind_ok, uncurry_apply_pair]
  all_goals
    obtain ⟨⟨cfg, t⟩, ran, ht⟩ := configure_returns ops
      (c := { s with inform_address := s.inform_address }) (n := n) (by exact hs) m
      (s.inform_address.getD DhcpAddress.unspecified)
    simp only [addr, Option.getD] at ran
    simp only [ran, bind_ok, uncurry_apply_pair]
    exact notice_returns ops ht _

end DhcpReturns
