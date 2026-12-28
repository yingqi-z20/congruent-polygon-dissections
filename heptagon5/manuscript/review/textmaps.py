"""Supply standard ToUnicode maps for the two books' legacy TeX fonts.

Use the original CMap data installed by TeX Live, including notices. Page
contents, links, glyphs, and outlines are independent of this text layer.
"""
import re
import subprocess
from pathlib import Path

from pypdf import PdfReader, PdfWriter
from pypdf.generic import DecodedStreamObject, NameObject


def attach(pdf):
    writer = PdfWriter(clone_from=str(pdf))
    maps = {}

    def stream(name):
        if name not in maps:
            flags = ["--format=cmap"] if name == "Adobe-GB1-UCS2" else []
            path = subprocess.check_output(["kpsewhich", *flags, name], text=True).strip()
            raw = Path(path).read_bytes()
            if b"begincmap" not in raw or b"endcmap" not in raw:
                raise ValueError(f"not a CMap: {path}")
            obj = DecodedStreamObject()
            obj.set_data(raw)
            maps[name] = writer._add_object(obj.flate_encode())
        return maps[name]

    for page in writer.pages:
        for ref in page["/Resources"]["/Font"].values():
            font = ref.get_object()
            if "/ToUnicode" in font:
                continue
            name = str(font["/BaseFont"]).split("+")[-1]
            if name.startswith("Fandol") and font.get("/Encoding") == "/Identity-H":
                info = font["/DescendantFonts"][0].get_object()["/CIDSystemInfo"]
                if (info["/Registry"], info["/Ordering"]) != ("Adobe", "GB1"):
                    raise ValueError(name)
                cmap = "Adobe-GB1-UCS2"
            elif re.fullmatch(r"CMSY\d+", name):
                cmap = "oms.cmap"
            elif re.fullmatch(r"CMEX\d+", name):
                cmap = "omx.cmap"
            else:
                raise ValueError(f"unmapped font: {name}")
            font[NameObject("/ToUnicode")] = stream(cmap)
    if maps:
        final = pdf.with_suffix(".mapped.pdf")
        writer.write(str(final))
        final.replace(pdf)


def verify(pdf):
    fonts = subprocess.check_output(["pdffonts", str(pdf)], text=True).splitlines()[2:]
    if not fonts or not all(line.split()[-5::2][:2] == ["yes", "yes"] for line in fonts):
        raise ValueError("missing embedded font or Unicode map")
    print(f"{len(fonts)} embedded fonts with ToUnicode mappings")
    r = PdfReader(str(pdf), strict=True)
    first = re.sub(r"\s+", "", r.pages[0].extract_text())
    if "正七边形" not in first or "¬Hepta.Five7" not in first:
        raise ValueError(first[:150])
    text = subprocess.check_output(["pdftotext", "-layout", str(pdf), "-"]).decode()
    if "\ufffd" in text:
        raise ValueError("replacement character in PDF")
    return text.rstrip("\f").split("\f")
