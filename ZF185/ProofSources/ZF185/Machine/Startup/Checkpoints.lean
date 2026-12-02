module
public import ZF185.Machine.Startup.Replay

@[expose] public section

namespace M185.Startup

/-- Boundary configurations of the blank run, encoded with the bit closest to
the head in the least significant position of each tape word. -/
def checkpoint1 : Packed := (32, 0x2b77d7ffffae7ffffffff2a7, 0x1f917)
def checkpoint2 : Packed := (6, 0x56, 0xfc8bf2a7fffffffffffffffe75ebffffee)
def checkpoint3 : Packed := (28, 0x2b77ffaae7fffffff, 0x7e45f9512ffffffffffff)
def checkpoint4 : Packed := (29, 0x55d55cfffffffffffffffffff, 0x3f22fcaffffff)
def checkpoint5 : Packed := (4, 0x3ab, 0x7e45f9d3fffffffffffffffffffffffffffcaad)
def checkpoint6 : Packed := (24, 0x576aaf3fffffffffffffffffffffffffff, 0xfc8bf5bffff)
def checkpoint7 : Packed := (23, 0x1556b79ffffffffffffffffffffffffffff, 0x3f22fcc7ffffff)
def checkpoint8 : Packed := (104, 0x15555e7ffffffffffffffffffffffffffffffffffff, 0x3f22fc)

end M185.Startup
