#!/usr/bin/env python3
"""Generate IP checks for the Internet captures (tcp_capture.py --targets).

ip_to_lean.py PACKAGE CAPTURE... [--verdicts LOG] [--network 10.77.0.0/30]

The packets themselves are TcpTrace/Traces/Internet/Packets<Group>.lean, which
tcp_to_lean.py --internet writes from the same captures; this writes
IpTrace/Traces/Internet/<Group>.lean with one IpTrace.Capture per connection
and #eval verdicts, or verdict theorems when --verdicts names the build log of
the #eval run."""

import argparse
import ipaddress
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tcp_to_lean import group_of, internet_connections, read_verdicts  # noqa: E402


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    parser.add_argument("captures", type=Path, nargs="+")
    parser.add_argument("--verdicts", type=Path)
    parser.add_argument("--network", type=ipaddress.IPv4Network, default="10.77.0.0/30",
                        help="the tapped host's network (its broadcast addresses)")
    parser.add_argument("--exclude", type=lambda s: s.split(","), default=[])
    args = parser.parse_args()
    connections = internet_connections(args.captures, set(args.exclude))
    verdicts = read_verdicts(args.verdicts, r"verdict ([a-zA-Z0-9]+) (conforms|unchecked|violates:[0-9]+)$") if args.verdicts else {}
    broadcasts = [int(args.network.broadcast_address), int(args.network.network_address)]
    groups = {}
    for name, capture in connections.items():
        groups.setdefault(group_of(name), {})[name] = capture
    directory = args.package / "IpTrace" / "Traces" / "Internet"
    directory.mkdir(parents=True, exist_ok=True)
    for group, members in groups.items():
        output = ["import IpTrace.Diagnose", f"import TcpTrace.Traces.Internet.Packets{group}", "",
                  f"/-! IP verdicts for the {group} connections (tools/ip_to_lean.py). -/", "",
                  "namespace IpTrace.Traces.Internet", "",
                  "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", ""]
        for name, capture in members.items():
            host = {bytes.fromhex(p["ip"])[12:16] for p in capture["packets"] if p["outgoing"]}
            if len(host) != 1:
                raise ValueError(f"{name}: the host sent from {len(host)} addresses")
            address = ipaddress.IPv4Address(host.pop())
            if address not in args.network:
                raise ValueError(f"{name}: host address {address} is outside {args.network}")
            output.extend([
                f"def {name} : Capture :=",
                f"  {{ host := {int(address)}",
                f"    broadcasts := [{', '.join(str(b) for b in broadcasts)}]",
                f"    packets := ofCaptured TcpTrace.Traces.Internet.{name}Packets }}", ""])
            if not args.verdicts:
                output.extend([
                    f'#eval IO.println ("verdict {name} " ++ verdictToken {name})',
                    f'#eval IO.println ("failures {name} " ++ toString (repr (failures {name})))'])
            else:
                verdict = verdicts.get(name)
                if verdict == "conforms":
                    output.append(f"theorem {name}_conforms : Conforms {name} :=\n"
                                  f"  conforms_of_problems (by decide +kernel)")
                elif verdict and verdict.startswith("violates:"):
                    index = int(verdict.split(":")[1])
                    output.append(f"theorem {name}_rejected : ¬ Conforms {name} :=\n"
                                  f"  not_conforms_of_problems (j := {index}) (by decide +kernel)")
                elif verdict == "unchecked":
                    output.append(f"theorem {name}_unchecked :\n"
                                  f"    (problems {name}).all (·.2 == .unchecked) = true := by decide +kernel")
                else:
                    raise ValueError(f"no verdict for {name}")
            output.append("")
        output.extend(["end IpTrace.Traces.Internet", ""])
        (directory / f"{group}.lean").write_text("\n".join(output), encoding="utf-8")
        print(f"{group}: {len(members)} connections")


if __name__ == "__main__":
    main()
